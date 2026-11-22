module

public import DartLean.Slop.FreeAlgebra.FreeAlgebraFir
import Mathlib.Tactic.NoncommRing

@[expose] public section

/-!
# Euclid's algorithm in a free algebra: greatest common right divisors

`DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean` proves that `K⟨σ⟩` satisfies Cohn's **weak algorithm**
(`FA.hasWeakAlgorithm_filtration`) and is therefore a fir (`FA.free_of_ideal`).  The fir
conclusion as stated there — *every one-sided ideal is a free module* — is not directly usable
for **relations**: what one needs in practice is Cohn's *trivialisation* of a vanishing sum
`∑ aᵢ bᵢ = 0`, and for two terms that is precisely the statement that two elements admitting a
nontrivial left relation have a **greatest common right divisor** with left-coprime cofactors.

This file proves that directly from the two-term weak algorithm, by Euclid's algorithm: one step
of the weak algorithm replaces the higher-degree member of a dependent pair by a lower-degree
one, and the relation is carried along by an elementary transformation.  No further Cohn theory
(no `n`-firs, no LCM module theory, no factorisation) is used.

## Main results

* `FA.exists_reduce_of_rel` — **one Euclidean step**: if `s·A + t·B = 0` with `s, t ≠ 0` and
  `deg A ≤ deg B`, then `deg (B - c·A) < deg B` for some `c`.
* `FA.exists_bezout_of_rel` — **gcrd with a Bézout certificate**: if `A`, `B` admit a nontrivial
  left relation `s·A + t·B = 0` then there are `d, p, q, r, u` with `A = p·d`, `B = q·d` and
  `d = r·A + u·B`.  (So `F·A + F·B = F·d`: `d` is a gcrd of `A` and `B`.)
* `FA.exists_coprime_of_rel` — the form used in applications: the cofactors `p`, `q` are
  **left coprime**, `r·p + u·q = 1`.
-/

namespace DartLean

namespace FA

open Filtration

variable {K : Type} [Field K] {σ : Type}

/-- The free algebra over a field is a domain: the weak algorithm contains the one-term weak
algorithm, which says exactly that the degree is additive on products. -/
theorem isDomain_fa [Finite σ] : IsDomain (FA K σ) := by
  classical
  let _ := Fintype.ofFinite σ
  exact (filtration K σ).isDomain_of_oneTerm
    ((filtration K σ).hasNTermWeakAlgorithm_of_hasWeakAlgorithm hasWeakAlgorithm_filtration 1)

/-- The two-element family `![A, B]`, as a family indexed by `Fin 2`. -/
noncomputable def pair (A B : FA K σ) : Fin 2 → FA K σ := fun i => if i = 0 then A else B

@[simp] theorem pair_zero (A B : FA K σ) : pair A B 0 = A := by simp [pair]

@[simp] theorem pair_one (A B : FA K σ) : pair A B 1 = B := by simp [pair]

theorem sum_pair (c : Fin 2 → FA K σ) (A B : FA K σ) :
    ∑ i, c i * pair A B i = c 0 * A + c 1 * B := by
  rw [Fin.sum_univ_two, pair_zero, pair_one]

/-- The restricted family at index `0` is identically zero. -/
theorem sum_restrict_zero (c : Fin 2 → FA K σ) (A B : FA K σ) :
    ∑ j : Fin 2, c j * (if (j : ℕ) < ((0 : Fin 2) : ℕ) then pair A B j else 0) = 0 :=
  Finset.sum_eq_zero fun j _ => by simp

/-- The restricted family at index `1` keeps only `A`. -/
theorem sum_restrict_one (c : Fin 2 → FA K σ) (A B : FA K σ) :
    ∑ j : Fin 2, c j * (if (j : ℕ) < ((1 : Fin 2) : ℕ) then pair A B j else 0) = c 0 * A := by
  rw [Fin.sum_univ_two]
  simp [pair]

/-- **One Euclidean step.**  If `A`, `B` are nonzero, `deg A ≤ deg B`, and there is a nontrivial
left relation `s·A + t·B = 0`, then the two-term weak algorithm reduces `B` modulo `A`. -/
theorem exists_reduce_of_rel [Finite σ] {A B : FA K σ} (hA : A ≠ 0) (hB : B ≠ 0)
    (hle : degFn A ≤ degFn B) {s t : FA K σ} (hs : s ≠ 0)
    (hrel : s * A + t * B = 0) : ∃ c : FA K σ, degFn (B - c * A) < degFn B := by
  classical
  let _ := Fintype.ofFinite σ
  have hdep : (filtration K σ).LeftDep (pair A B) := by
    refine Or.inr ⟨pair s t, ?_⟩
    rw [sum_pair, pair_zero, pair_one, hrel]
    have hbot : (filtration K σ).deg (0 : FA K σ) = ⊥ := by simp [degFn_eq_bot_iff]
    rw [hbot]
    refine lt_of_lt_of_le ?_ (Finset.le_sup (f := fun i => (filtration K σ).deg (pair s t i)
      + (filtration K σ).deg (pair A B i)) (Finset.mem_univ (0 : Fin 2)))
    simp only [pair_zero, filtration_deg]
    rw [bot_lt_iff_ne_bot]
    intro hc
    rcases WithBot.add_eq_bot.mp hc with h | h
    · exact hs (degFn_eq_bot_iff.mp h)
    · exact hA (degFn_eq_bot_iff.mp h)
  obtain ⟨i, hi⟩ := hasWeakAlgorithm_filtration (Fin 2) (pair A B) hdep
    (fun i => (i : ℕ)) (fun i j h => Fin.ext (by exact_mod_cast h)) (by
      intro i j hij
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
        rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
      · exact absurd hij (lt_irrefl _)
      · simp
      · simp only [pair_zero, pair_one, filtration_deg] at hij
        exact absurd hij (not_lt_of_ge hle)
      · exact absurd hij (lt_irrefl _))
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
  · exfalso
    rcases hi with h | ⟨c, hc, -⟩
    · exact hA (by simpa using h)
    · rw [sum_restrict_zero, sub_zero] at hc
      exact absurd hc (lt_irrefl _)
  · rcases hi with h | ⟨c, hc, -⟩
    · exact absurd (by simpa using h) hB
    · refine ⟨c 0, ?_⟩
      rw [sum_restrict_one] at hc
      simpa using hc

/-- The natural-number degree of an element, `0` for `0`. -/
noncomputable def ndeg (f : FA K σ) : ℕ := (degFn f).unbotD 0

theorem degFn_eq_ndeg [Finite σ] {f : FA K σ} (hf : f ≠ 0) : degFn f = (ndeg f : WithBot ℕ) := by
  classical
  let _ := Fintype.ofFinite σ
  rw [ndeg, degFn_eq_length_lw hf]
  simp

theorem ndeg_lt_ndeg [Finite σ] {f g : FA K σ} (hf : f ≠ 0) (hg : g ≠ 0)
    (h : degFn f < degFn g) : ndeg f < ndeg g := by
  rw [degFn_eq_ndeg hf, degFn_eq_ndeg hg] at h
  exact_mod_cast h

/-- **Euclid's algorithm in `K⟨σ⟩`.**  If `A` and `B` admit a nontrivial left relation, they have
a greatest common right divisor `d`, together with a Bézout certificate `d = r·A + u·B`. -/
theorem exists_bezout_of_rel [Finite σ] :
    ∀ n : ℕ, ∀ A B : FA K σ, ndeg A + ndeg B ≤ n →
      ∀ s t : FA K σ, (s ≠ 0 ∨ t ≠ 0) → s * A + t * B = 0 →
      ∃ d p q r u : FA K σ, A = p * d ∧ B = q * d ∧ d = r * A + u * B := by
  have hdom : IsDomain (FA K σ) := isDomain_fa
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A B hn s t hst hrel
    by_cases hA : A = 0
    · exact ⟨B, 0, 1, 0, 1, by simp [hA], by simp, by simp [hA]⟩
    by_cases hB : B = 0
    · exact ⟨A, 1, 0, 1, 0, by simp, by simp [hB], by simp [hB]⟩
    -- both coefficients are nonzero
    have hs : s ≠ 0 := by
      rcases hst with h | h
      · exact h
      · intro hc
        rw [hc, zero_mul, zero_add] at hrel
        exact h (by rcases mul_eq_zero.mp hrel with h' | h' <;> simp_all)
    have ht : t ≠ 0 := by
      intro hc
      rw [hc, zero_mul, add_zero] at hrel
      exact hs (by rcases mul_eq_zero.mp hrel with h' | h' <;> simp_all)
    rcases le_or_gt (degFn A) (degFn B) with hle | hlt
    · obtain ⟨c, hc⟩ := exists_reduce_of_rel hA hB hle hs hrel
      by_cases hB' : B - c * A = 0
      · exact ⟨A, 1, c, 1, 0, by simp, by rw [← sub_eq_zero]; simpa using hB', by simp⟩
      have hmeas : ndeg A + ndeg (B - c * A) < n := by
        have := ndeg_lt_ndeg hB' hB hc
        omega
      obtain ⟨d, p, q', r, u', hAp, hBq, hd⟩ :=
        ih _ hmeas A (B - c * A) le_rfl (s + t * c) t (Or.inr ht) (by
          have : (s + t * c) * A + t * (B - c * A) = s * A + t * B := by noncomm_ring
          rw [this, hrel])
      refine ⟨d, p, q' + c * p, r - u' * c, u', hAp, ?_, ?_⟩
      · have : B = (B - c * A) + c * A := by noncomm_ring
        rw [this, hBq, hAp, add_mul, mul_assoc]
      · rw [hd]; noncomm_ring
    · obtain ⟨c, hc⟩ := exists_reduce_of_rel hB hA (le_of_lt hlt) ht
        (by rw [add_comm]; exact hrel)
      by_cases hA' : A - c * B = 0
      · exact ⟨B, c, 1, 0, 1, by rw [← sub_eq_zero]; simpa using hA', by simp, by simp⟩
      have hmeas : ndeg (A - c * B) + ndeg B < n := by
        have := ndeg_lt_ndeg hA' hA hc
        omega
      obtain ⟨d, p', q, r', u, hAp, hBq, hd⟩ :=
        ih _ hmeas (A - c * B) B le_rfl s (t + s * c) (Or.inl hs) (by
          have : s * (A - c * B) + (t + s * c) * B = s * A + t * B := by noncomm_ring
          rw [this, hrel])
      refine ⟨d, p' + c * q, q, r', u - r' * c, ?_, hBq, ?_⟩
      · have : A = (A - c * B) + c * B := by noncomm_ring
        rw [this, hAp, hBq, add_mul, mul_assoc]
      · rw [hd]; noncomm_ring

/-- **The trivialisation of a two-term relation in `K⟨σ⟩`.**  A nontrivial left relation
`s·A + t·B = 0` forces `A` and `B` to have a common right factor `d` with **left coprime**
cofactors: `A = p·d`, `B = q·d` and `r·p + u·q = 1`. -/
theorem exists_coprime_of_rel [Finite σ] {A B s t : FA K σ} (hA : A ≠ 0) (hst : s ≠ 0 ∨ t ≠ 0)
    (hrel : s * A + t * B = 0) :
    ∃ d p q r u : FA K σ, A = p * d ∧ B = q * d ∧ r * p + u * q = 1 := by
  have hdom : IsDomain (FA K σ) := isDomain_fa
  obtain ⟨d, p, q, r, u, hAp, hBq, hd⟩ :=
    exists_bezout_of_rel (ndeg A + ndeg B) A B le_rfl s t hst hrel
  have hd0 : d ≠ 0 := by
    intro hc
    rw [hc, mul_zero] at hAp
    exact hA hAp
  refine ⟨d, p, q, r, u, hAp, hBq, ?_⟩
  have : (r * p + u * q) * d = 1 * d := by
    rw [one_mul, add_mul, mul_assoc, mul_assoc, ← hAp, ← hBq, ← hd]
  exact mul_right_cancel₀ hd0 this

end FA

end DartLean
