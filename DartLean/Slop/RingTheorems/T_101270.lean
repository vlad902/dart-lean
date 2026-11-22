module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Radicals.Levitzki
public import DartLean.Slop.Radicals.PrimitiveRing
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.Slop.RingProperties.P_74.Def
public import DartLean.Slop.RingProperties.P_75.Def
public import DartLean.Slop.Socle.VRing

@[expose] public section

universe u

namespace DartLean

/-! # `T_101270`: a countable prime V ring is primitive

*prime ∧ V ring (R) ∧ countable ⟹ primitive (R)*, and its mirror.

**Proof** (left-handed, as formalized; the right-handed rule is this at `Rᵐᵒᵖ`).

* **Lemma S** (`exists_mem_mul_self_of_vRing`, Michler–Villamayor Cor. 2.2 elementwise): over a
  left V ring every two-sided ideal `I` is *left s-unital*: each `y ∈ I` is `u * y` for some `u ∈ I`.
* **Thread.** Enumerate the nonzero elements `a 0, a 1, …` and let `Iₙ = R aₙ R`.  Put `y 0 = 1`
  and `yₙ₊₁ = yₙ sₙ aₙ ≠ 0` (primeness).  Then `yₙ₊₁ ∈ Iₙ`, so by Lemma S `uₙ yₙ₊₁ = yₙ₊₁` with
  `uₙ ∈ Iₙ`; as `y_M ∈ yₙ₊₁ R` for `M > n`, also `uₙ y_M = y_M`.
* **Filter left ideal.** `L = {x | x y_M = 0 for all large M}` is a left ideal, misses `1` (every
  `y_M ≠ 0`) and contains every `1 - uₙ`.  A maximal left ideal `K ⊇ L` therefore contains no
  `Iₙ`, so its core (the largest two-sided ideal inside it) is zero, and `R ⧸ K` is a faithful
  simple left module.

V-ness is used only through Lemma S (`isPrimitive_of_countable_of_prime_of_sUnital` takes left
s-unital ideals as its hypothesis, so it also covers left weakly regular rings), primeness only for
the thread, countability only to enumerate the `Iₙ`.  The argument works verbatim for a prime ring
with left s-unital ideals and a countable coinitial family of nonzero ideals.

**Extra hypothesis `[Nontrivial R]`.** The zero ring satisfies the elementwise `P_9` vacuously and
is a countable V ring, but has no simple module; same artefact as in `T_577`.

**Literature.** Generalizes J. W. Fisher, R. L. Snider, *Prime von Neumann regular rings and
primitive group algebras*, Proc. Amer. Math. Soc. **44** (1974), 244–250, Theorem 1.1 (which needs
a nonzero idempotent in every nonzero one-sided ideal); H. Tsutsui (RIMS report 2025), Prop. 3
(fully prime, fully idempotent, countably many ideals) is a special case.  J. W. Fisher's question
(*Von Neumann regular rings versus V-rings*, Ring Theory (Oklahoma 1973), Dekker 1974, Problem 3:
is every prime V ring primitive?) is still open in general; B. Davvaz, Z. Nazemian,
A. K. Srivastava, *V-rings versus Σ-V rings*, J. Algebra Appl. **18** (2019) 1950032 restate it
with no countable case.  No published source is known. -/

namespace FisherV

variable {R : Type u} [Ring R]

/-- **Countable prime rings with left s-unital ideals are left primitive.**  The hypothesis
`hS` says every two-sided ideal (a left ideal closed under right multiplication) is left
s-unital. -/
theorem isPrimitive_of_countable_of_prime_of_sUnital [Nontrivial R] [Countable R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hS : ∀ I : Ideal R, (∀ x ∈ I, ∀ r : R, x * r ∈ I) → ∀ y ∈ I, ∃ u ∈ I, y = u * y) :
    P_74.left R := by
  classical
  have : Nonempty {r : R // r ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat {r : R // r ≠ 0}
  set a : ℕ → R := fun n => (enum n).val with ha
  have ha0 : ∀ n, a n ≠ 0 := fun n => (enum n).property
  -- the primeness step
  have hstep : ∀ y b : R, ∃ s : R, y ≠ 0 → b ≠ 0 → y * s * b ≠ 0 := by
    intro y b
    by_cases h : ∃ s : R, y * s * b ≠ 0
    · obtain ⟨s, hs⟩ := h; exact ⟨s, fun _ _ => hs⟩
    · push Not at h
      refine ⟨0, fun hy hb => ?_⟩
      rcases hprime y b h with h' | h'
      · exact absurd h' hy
      · exact absurd h' hb
  choose S hS' using hstep
  -- the thread
  obtain ⟨y, hy0, hysucc⟩ : ∃ y : ℕ → R, y 0 = 1 ∧ ∀ n, y (n + 1) = y n * S (y n) (a n) * a n :=
    ⟨fun n => Nat.rec 1 (fun n z => z * S z (a n) * a n) n, rfl, fun _ => rfl⟩
  have hyne : ∀ n, y n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hy0]; exact one_ne_zero
    | succ n ih => rw [hysucc n]; exact hS' _ _ ih (ha0 n)
  have hymem : ∀ n, y (n + 1) ∈ Levitzki.mulRightIdeal (a n) := by
    intro n
    rw [hysucc n]
    have := Levitzki.mem_mulRightIdeal_self (a n)
    simpa [smul_eq_mul] using Ideal.mul_mem_left _ (y n * S (y n) (a n)) this
  have hunit : ∀ n, ∃ u ∈ Levitzki.mulRightIdeal (a n), y (n + 1) = u * y (n + 1) := fun n =>
    hS _ (fun _ hx t => Levitzki.mulRightIdeal_mul_mem hx t) _ (hymem n)
  choose u hu hyu using hunit
  -- `u n` fixes every later `y`
  have hfix : ∀ n k, u n * y (n + 1 + k) = y (n + 1 + k) := by
    intro n k
    induction k with
    | zero => exact (hyu n).symm
    | succ k ih =>
      rw [← add_assoc, hysucc, ← mul_assoc, ← mul_assoc, ih]
  -- the filter left ideal
  let L : Ideal R :=
    { carrier := {x | ∃ N, ∀ M, N ≤ M → x * y M = 0}
      add_mem' := by
        rintro x z ⟨N₁, h₁⟩ ⟨N₂, h₂⟩
        exact ⟨max N₁ N₂, fun M hM => by
          rw [add_mul, h₁ M (le_of_max_le_left hM), h₂ M (le_of_max_le_right hM), add_zero]⟩
      zero_mem' := ⟨0, fun M _ => zero_mul _⟩
      smul_mem' := by
        rintro s x ⟨N, h⟩
        exact ⟨N, fun M hM => by rw [smul_eq_mul, mul_assoc, h M hM, mul_zero]⟩ }
  have hLtop : L ≠ ⊤ := by
    rw [Ne, Ideal.eq_top_iff_one]
    rintro ⟨N, hN⟩
    exact hyne N (by simpa using hN N le_rfl)
  have hLu : ∀ n, 1 - u n ∈ L := fun n => ⟨n + 1, fun M hM => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hM
    rw [sub_mul, one_mul, hfix, sub_self]⟩
  obtain ⟨K, hK, hLK⟩ := L.exists_le_maximal hLtop
  refine PrimitiveRing.isPrimitive_of_isMaximal_of_core_eq_bot hK fun r hr => ?_
  by_contra hcon
  push Not at hcon
  obtain ⟨n, hn⟩ := henum ⟨r, hr⟩
  have hran : a n = r := by simp [ha, hn]
  have hle : Levitzki.mulRightIdeal (a n) ≤ K := by
    refine Levitzki.mulRightIdeal_le fun w => ?_
    rw [hran]
    exact hcon w
  have h1 : (1 : R) ∈ K := by
    have := K.add_mem (hLK (hLu n)) (hle (hu n))
    rwa [sub_add_cancel] at this
  exact hK.ne_top ((Ideal.eq_top_iff_one K).mpr h1)

/-- A countable prime left V ring is left primitive. -/
theorem isPrimitive_of_countable_of_prime_of_vRing [Nontrivial R] [Countable R]
    (hprime : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0)
    (hV : ∀ (M : Type u) [AddCommGroup M] [Module R M],
      sInf {N : Submodule R M | IsCoatom N} = ⊥) :
    P_74.left R :=
  isPrimitive_of_countable_of_prime_of_sUnital hprime fun _ hI _ hy =>
    exists_mem_mul_self_of_vRing hV hI hy

end FisherV

variable {R : Type u} [Ring R]

/-- **T_101270, mirror** (side codes `0:9 ∧ 2:75 ∧ 0:149 ⟹ 2:74`): a countable prime left V ring
is left primitive. -/
theorem T_101270_left [Nontrivial R] : P_9 R ∧ P_75.left R ∧ P_149 R → P_74.left R := by
  rintro ⟨h9, h75, h149⟩
  have : Countable R := h149
  exact FisherV.isPrimitive_of_countable_of_prime_of_vRing h9 h75

/-- **T_101270** (side codes `0:9 ∧ 3:75 ∧ 0:149 ⟹ 3:74`): a countable prime right V ring is
right primitive.  `T_101270_left` at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_101270 [Nontrivial R] : P_9 R ∧ P_75.right R ∧ P_149 R → P_74.right R := by
  rintro ⟨h9, h75, h149⟩
  exact T_101270_left (R := Rᵐᵒᵖ)
    ⟨(P_9.symmetric_iff R).mp h9, h75, (P_149.symmetric_iff R).mp h149⟩

end DartLean
