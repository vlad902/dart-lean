module

public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section

namespace DartLean

open Polynomial

/-! # The Hilbert basis theorem for noncommutative rings

Mathlib's `Polynomial.isNoetherianRing` (`Mathlib/RingTheory/Polynomial/Basic.lean`) proves the
Hilbert basis theorem — `R` Noetherian implies `R[X]` Noetherian — but its ambient section fixes
`[CommRing R]` throughout (`variable [CommRing R] [CommRing S] [AddCommGroup M] [Module R M]`,
line 680 of that file), and the key ingredient `Ideal.mem_leadingCoeffNth` lives inside a
`section CommSemiring`. Concretely, the mathlib proof repeatedly multiplies a member of a left
ideal `I` of `R[X]` on the *right* by a power of `X` and needs the result to stay in `I`
(`Ideal.mul_mem_right`, which for a general noncommutative ring requires `I` to be *two-sided*
(`[I.IsTwoSided]`) — automatic when `R[X]` is commutative, not otherwise).

This is not really an obstruction: `X` (hence every `X ^ k`) is *central* in `R[X]` even when `R`
is not commutative (`Polynomial.commute_X_pow`), so right-multiplication by `X ^ k` coincides with
left-multiplication, which any left ideal is closed under by definition — no two-sidedness needed.
Substituting this observation (`mul_X_pow_mem` below) for every use of `Ideal.mul_mem_right` in
mathlib's proof, and restating the handful of lemmas that were only proved in the `CommSemiring`
section (`Ideal.mem_leadingCoeffNth`, `Ideal.leadingCoeffNth_mono`) for a general `Semiring`/`Ring`,
reproduces the full noncommutative Hilbert basis theorem essentially verbatim.

This is the classical fact that a polynomial ring over a right-Noetherian (in our left-handed
convention: left-Noetherian) ring is right-Noetherian; see e.g. McConnell–Robson,
*Noncommutative Noetherian Rings*, Theorem 1.12, or Lam, *A First Course in Noncommutative Rings*,
Theorem (1.14) / the surrounding discussion of Hilbert's basis theorem for skew polynomial rings.

Used by `DartLean/Slop/RingProperties/P_64/Meta.lean`'s `MP_12_P_64`. -/

variable {R : Type*}

section Semiring

variable [Semiring R]

/-- **The key substitute for `Ideal.mul_mem_right`.** For *any* left ideal `I` of `R[X]` (no
two-sidedness needed) and `f ∈ I`, also `f * X ^ k ∈ I`: `X ^ k` is central in `R[X]`
(`Polynomial.commute_X_pow`) even when `R` is noncommutative, so `f * X ^ k = X ^ k * f`, and the
latter lies in `I` simply because `I` is closed under left multiplication by any element of
`R[X]`, in particular `X ^ k`. -/
theorem mul_X_pow_mem {I : Ideal R[X]} {f : R[X]} (hf : f ∈ I) (k : ℕ) : f * X ^ k ∈ I := by
  rw [← (Polynomial.commute_X_pow f k).eq]
  exact I.mul_mem_left _ hf

/-- `Ideal.mem_leadingCoeffNth`, restated for a general `Semiring R` (mathlib's version lives in a
`CommSemiring` section only because of the ambient section variables, not because the proof needs
commutativity: the one noncommutativity-sensitive step, multiplying a member of `I` by `X ^ k` on
the right, is handled by `mul_X_pow_mem` instead of `Ideal.mul_mem_right`). -/
theorem mem_leadingCoeffNth (I : Ideal R[X]) (n : ℕ) (x : R) :
    x ∈ I.leadingCoeffNth n ↔ ∃ p ∈ I, degree p ≤ n ∧ p.leadingCoeff = x := by
  simp only [Ideal.leadingCoeffNth, Ideal.degreeLE, Submodule.mem_map, lcoeff_apply,
    Submodule.mem_inf, mem_degreeLE]
  constructor
  · rintro ⟨p, ⟨hpdeg, hpI⟩, rfl⟩
    rcases lt_or_eq_of_le hpdeg with hpdeg | hpdeg
    · refine ⟨0, I.zero_mem, bot_le, ?_⟩
      rw [leadingCoeff_zero, eq_comm]
      exact coeff_eq_zero_of_degree_lt hpdeg
    · refine ⟨p, hpI, le_of_eq hpdeg, ?_⟩
      rw [Polynomial.leadingCoeff, natDegree, hpdeg, Nat.cast_withBot, WithBot.unbotD_coe]
  · rintro ⟨p, hpI, hpdeg, rfl⟩
    have heq : natDegree p + (n - natDegree p) = n :=
      add_tsub_cancel_of_le (natDegree_le_of_degree_le hpdeg)
    refine ⟨p * X ^ (n - natDegree p), ⟨?_, mul_X_pow_mem hpI _⟩, ?_⟩
    · apply le_trans (degree_mul_le _ _) _
      apply le_trans (add_le_add degree_le_natDegree (degree_X_pow_le _)) _
      rw [← Nat.cast_add, heq]
    · rw [Polynomial.leadingCoeff, ← coeff_mul_X_pow p (n - natDegree p), heq]

/-- `Ideal.leadingCoeffNth_mono`, restated for a general `Semiring R` (same reason as
`mem_leadingCoeffNth` above). -/
theorem leadingCoeffNth_mono (I : Ideal R[X]) {m n : ℕ} (H : m ≤ n) :
    I.leadingCoeffNth m ≤ I.leadingCoeffNth n := by
  intro r hr
  rw [mem_leadingCoeffNth] at hr ⊢
  rcases hr with ⟨p, hpI, hpdeg, rfl⟩
  refine ⟨p * X ^ (n - m), mul_X_pow_mem hpI _, ?_, leadingCoeff_mul_X_pow⟩
  refine le_trans (degree_mul_le _ _) ?_
  grw [hpdeg, degree_X_pow_le]
  rw [← Nat.cast_add, add_tsub_cancel_of_le H]

end Semiring

section Ring

variable [Ring R]

/-- `Ideal.is_fg_degreeLE`, restated for a general `Ring R` (mathlib's proof, unlike the two
lemmas above, never touches `Ideal.mul_mem_right` at all — it is only stated inside a `CommRing`
section by coincidence of file layout, not because it needs commutativity). -/
theorem is_fg_degreeLE [IsNoetherianRing R] (I : Ideal R[X]) (n : ℕ) :
    Submodule.FG (I.degreeLE n) :=
  letI := Classical.decEq R
  isNoetherian_submodule_left.1
    (isNoetherian_of_fg_of_noetherian _ ⟨_, degreeLE_eq_span_X_pow.symm⟩) _

/-- **The Hilbert basis theorem, for a general (possibly noncommutative) ring.** If `R` is
Noetherian then so is `R[X]`. This is mathlib's `Polynomial.isNoetherianRing` proof, verbatim
except for the substitutions documented at the top of this file. -/
theorem isNoetherianRing_polynomial [inst : IsNoetherianRing R] : IsNoetherianRing R[X] :=
  isNoetherianRing_iff.2
    ⟨fun I : Ideal R[X] =>
      let M := inst.wf.min (Set.range I.leadingCoeffNth) ⟨_, ⟨0, rfl⟩⟩
      have hm : M ∈ Set.range I.leadingCoeffNth := WellFounded.min_mem _ _ _
      let ⟨N, HN⟩ := hm
      let ⟨s, hs⟩ := is_fg_degreeLE I N
      have hm2 : ∀ k, I.leadingCoeffNth k ≤ M := fun k =>
        Or.casesOn (le_or_gt k N) (fun h => HN ▸ leadingCoeffNth_mono I h) fun h _ hx =>
          Classical.by_contradiction fun hxm =>
            have : ¬M < I.leadingCoeffNth k := by
              refine WellFounded.not_lt_min inst.wf _ ?_; exact ⟨k, rfl⟩
            this ⟨HN ▸ leadingCoeffNth_mono I (le_of_lt h), fun H => hxm (H hx)⟩
      have hs2 : ∀ {x}, x ∈ I.degreeLE N → x ∈ Ideal.span (↑s : Set R[X]) :=
        hs ▸ fun hx =>
          Submodule.span_induction (hx := hx) (fun _ hx => Ideal.subset_span hx) (Ideal.zero_mem _)
            (fun _ _ _ _ => Ideal.add_mem _) fun c f _ hf => f.C_mul' c ▸ Ideal.mul_mem_left _ _ hf
      ⟨s, le_antisymm (Ideal.span_le.2 fun x hx =>
          have : x ∈ I.degreeLE N := hs ▸ Submodule.subset_span hx
          this.2) <| by
        have heq : Submodule.span R[X] ↑s = Ideal.span ↑s := rfl
        rw [heq]
        intro p hp
        generalize hn : p.natDegree = k
        induction k using Nat.strong_induction_on generalizing p with | _ k ih
        rcases le_or_gt k N with h | h
        · subst k
          refine hs2 ⟨Polynomial.mem_degreeLE.2
            (le_trans Polynomial.degree_le_natDegree <| WithBot.coe_le_coe.2 h), hp⟩
        · have hp0 : p ≠ 0 := by
            rintro rfl
            cases hn
            exact Nat.not_lt_zero _ h
          have hnontriv : (0 : R) ≠ 1 := by
            intro h0
            apply hp0
            ext i
            refine (mul_one _).symm.trans ?_
            rw [← h0, mul_zero]
            rfl
          have : Nontrivial R := ⟨⟨0, 1, hnontriv⟩⟩
          have hpmemN : p.leadingCoeff ∈ I.leadingCoeffNth N := by
            rw [HN]
            exact hm2 k ((mem_leadingCoeffNth I _ _).2
              ⟨_, hp, hn ▸ Polynomial.degree_le_natDegree, rfl⟩)
          rw [mem_leadingCoeffNth] at hpmemN
          rcases hpmemN with ⟨q, hq, hdq, hlqp⟩
          have hq0 : q ≠ 0 := by
            intro H
            rw [← Polynomial.leadingCoeff_eq_zero] at H
            rw [hlqp, Polynomial.leadingCoeff_eq_zero] at H
            exact hp0 H
          have h1 : p.degree = (q * Polynomial.X ^ (k - q.natDegree)).degree := by
            rw [Polynomial.degree_mul', Polynomial.degree_X_pow]
            · rw [Polynomial.degree_eq_natDegree hp0, Polynomial.degree_eq_natDegree hq0]
              rw [← Nat.cast_add, add_tsub_cancel_of_le, hn]
              · refine le_trans (Polynomial.natDegree_le_of_degree_le hdq) (le_of_lt h)
            rw [Polynomial.leadingCoeff_X_pow, mul_one]
            exact mt Polynomial.leadingCoeff_eq_zero.1 hq0
          have h2 : p.leadingCoeff = (q * Polynomial.X ^ (k - q.natDegree)).leadingCoeff := by
            rw [← hlqp, Polynomial.leadingCoeff_mul_X_pow]
          have hlt := Polynomial.degree_sub_lt_left h1 hp0 h2
          rw [Polynomial.degree_eq_natDegree hp0] at hlt
          rw [← sub_add_cancel p (q * Polynomial.X ^ (k - q.natDegree))]
          refine (Ideal.span (s : Set R[X])).add_mem ?_ (mul_X_pow_mem (hs2
            ⟨Polynomial.mem_degreeLE.2 hdq, hq⟩) _)
          by_cases hpq : p - q * Polynomial.X ^ (k - q.natDegree) = 0
          · rw [hpq]
            exact Ideal.zero_mem _
          refine ih _ ?_ (I.sub_mem hp (mul_X_pow_mem hq _)) rfl
          rwa [Polynomial.degree_eq_natDegree hpq, Nat.cast_lt, hn] at hlt⟩⟩

end Ring

end DartLean
