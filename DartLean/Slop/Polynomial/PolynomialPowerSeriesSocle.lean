module

public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

open Polynomial PowerSeries

/-! # `R[X]` and `R⟦X⟧` never have a minimal left ideal

For **every** ring `R` (no commutativity, no nontriviality), neither `R[X]` nor `R⟦X⟧` has a
simple left ideal, so `socle R[X] = socle R⟦X⟧ = ⊥`.

The argument is the "bottom coefficient" one: if `I` were a minimal (simple) left ideal and
`0 ≠ f ∈ I`, then `X * f ≠ 0` also lies in `I`, so minimality forces `I = R[X] · (X * f)`, hence
`f = g * (X * f)` for some `g`.  Reading this at the least index `d` with `f.coeff d ≠ 0` gives
a contradiction, because every coefficient of `X * f` below `d + 1` vanishes, so
`(g * (X * f)).coeff d = 0`.  (Degrees would *not* work: in a ring with zero divisors
`deg (g * h)` can drop.  Orders never drop.)

This is the exact mirror of the classical fact that a polynomial or power-series ring has no
minimal one-sided ideals (Lam, *A First Course in Noncommutative Rings*, 2nd ed., §11).

**Consequences it pays for.** Any property phrased *only* in terms of the socle, or in terms of
simple left ideals, is automatic for `R[X]`/`R⟦X⟧`: `P_99` (finitely generated socle — the socle
is `⊥`, which is f.g.) and `P_107` (simple-injective — the hypothesis "`f` has simple range" is
never satisfiable) both become one-liners in *both* the `MP_12` and the `MP_14` column.

`MP_12`/`MP_14` infrastructure. -/

section Coeff

variable {R : Type*} [Semiring R]

/-- Bottom-coefficient rule for polynomials (the mirror of
`Polynomial.coeff_mul_add_eq_of_natDegree_le`, which is the top-coefficient rule): if `p` vanishes below
index `n` and `q` below index `m`, then `(p * q).coeff (n + m) = p.coeff n * q.coeff m`. -/
theorem polynomial_coeff_mul_of_lt_eq_zero {p q : R[X]} {n m : ℕ}
    (hp : ∀ i < n, p.coeff i = 0) (hq : ∀ j < m, q.coeff j = 0) :
    (p * q).coeff (n + m) = p.coeff n * q.coeff m := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_single (n, m) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ n := by
      rintro rfl
      have : j = m := by omega
      exact hne (by rw [this])
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hp i h, zero_mul]
    · have hj : j < m := by omega
      rw [hq j hj, mul_zero]
  · intro h
    simp [Finset.mem_antidiagonal] at h

/-- If `q` vanishes below index `m`, so does `p * q` (polynomials). -/
theorem polynomial_coeff_mul_eq_zero_of_lt {p q : R[X]} {m k : ℕ}
    (hq : ∀ j < m, q.coeff j = 0) (hk : k < m) : (p * q).coeff k = 0 := by
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  have : j < m := by omega
  rw [hq j this, mul_zero]

/-- If `q` vanishes below index `m`, so does `p * q` (power series). -/
theorem powerSeries_coeff_mul_eq_zero_of_lt {p q : R⟦X⟧} {m k : ℕ}
    (hq : ∀ j < m, coeff j q = 0) (hk : k < m) : coeff k (p * q) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  rintro ⟨i, j⟩ hij
  rw [Finset.mem_antidiagonal] at hij
  have : j < m := by omega
  rw [hq j this, mul_zero]

end Coeff

section NoSimple

variable {R : Type*} [Ring R]

/-- **`R[X]` has no simple left ideal**, for any ring `R`. -/
theorem not_isSimpleModule_ideal_polynomial (I : Ideal R[X]) : ¬ IsSimpleModule R[X] I := by
  intro hI
  rw [isSimpleModule_iff_isAtom] at hI
  -- pick a nonzero `f ∈ I`
  obtain ⟨f, hfI, hf⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI.1 (le_bot_iff.mp fun x hx => hcon x hx)
  -- `X * f ≠ 0`
  have hXf : (X : R[X]) * f ≠ 0 := by
    intro hc
    refine hf (AddMonoidAlgebra.ext <| Finsupp.ext fun n => ?_)
    have := congrArg (fun p => p.coeff (n + 1)) hc
    simpa [Polynomial.coeff_X_mul] using this
  -- minimality forces `I = R[X] · (X * f)`
  have hmem : (X : R[X]) * f ∈ I := I.mul_mem_left _ hfI
  have hspanle : Ideal.span {(X : R[X]) * f} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  have hspan : Ideal.span {(X : R[X]) * f} = I := by
    refine ((hI.le_iff).mp hspanle).resolve_left fun hc => hXf ?_
    have : (X : R[X]) * f ∈ (⊥ : Ideal R[X]) := hc ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using this
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp
    (show f ∈ Submodule.span R[X] {(X : R[X]) * f} by
      rw [Ideal.submodule_span_eq]; exact hspan ▸ hfI)
  -- read the identity `f = g * (X * f)` at the least index where `f` is nonzero
  have hex : ∃ n, f.coeff n ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (AddMonoidAlgebra.ext <| Finsupp.ext fun n => by simp [hcon n])
  classical
  set d := Nat.find hex with hd
  have hdne : f.coeff d ≠ 0 := Nat.find_spec hex
  have hlow : ∀ j < d + 1, ((X : R[X]) * f).coeff j = 0 := by
    intro j hj
    match j with
    | 0 => simp
    | (i + 1) =>
      rw [Polynomial.coeff_X_mul]
      by_contra hc
      have hle : Nat.find hex ≤ i := Nat.find_le hc
      omega
  have : f.coeff d = 0 := by
    conv_lhs => rw [← hg]
    rw [smul_eq_mul]
    exact polynomial_coeff_mul_eq_zero_of_lt hlow (Nat.lt_succ_self d)
  exact hdne this

/-- **`R⟦X⟧` has no simple left ideal**, for any ring `R`. -/
theorem not_isSimpleModule_ideal_powerSeries (I : Ideal R⟦X⟧) : ¬ IsSimpleModule R⟦X⟧ I := by
  intro hI
  rw [isSimpleModule_iff_isAtom] at hI
  obtain ⟨f, hfI, hf⟩ : ∃ f ∈ I, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hI.1 (le_bot_iff.mp fun x hx => hcon x hx)
  have hXf : (X : R⟦X⟧) * f ≠ 0 := by
    intro hc
    refine hf (PowerSeries.ext fun n => ?_)
    have := congrArg (fun p => PowerSeries.coeff (n + 1) p) hc
    simpa [PowerSeries.coeff_succ_X_mul] using this
  have hmem : (X : R⟦X⟧) * f ∈ I := I.mul_mem_left _ hfI
  have hspanle : Ideal.span {(X : R⟦X⟧) * f} ≤ I := by
    rw [Ideal.span_le, Set.singleton_subset_iff]; exact hmem
  have hspan : Ideal.span {(X : R⟦X⟧) * f} = I := by
    refine ((hI.le_iff).mp hspanle).resolve_left fun hc => hXf ?_
    have : (X : R⟦X⟧) * f ∈ (⊥ : Ideal R⟦X⟧) := hc ▸ Ideal.subset_span (Set.mem_singleton _)
    simpa using this
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp
    (show f ∈ Submodule.span R⟦X⟧ {(X : R⟦X⟧) * f} by
      rw [Ideal.submodule_span_eq]; exact hspan ▸ hfI)
  have hex : ∃ n, coeff n f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hf (PowerSeries.ext fun n => by simp [hcon n])
  classical
  set d := Nat.find hex with hd
  have hdne : coeff d f ≠ 0 := Nat.find_spec hex
  have hlow : ∀ j < d + 1, coeff j ((X : R⟦X⟧) * f) = 0 := by
    intro j hj
    match j with
    | 0 => simp
    | (i + 1) =>
      rw [PowerSeries.coeff_succ_X_mul]
      by_contra hc
      have hle : Nat.find hex ≤ i := Nat.find_le hc
      omega
  have : coeff d f = 0 := by
    conv_lhs => rw [← hg]
    rw [smul_eq_mul]
    exact powerSeries_coeff_mul_eq_zero_of_lt hlow (Nat.lt_succ_self d)
  exact hdne this

/-- The socle of a polynomial ring is zero (there are no minimal left ideals at all). -/
theorem socle_polynomial_eq_bot : Ring.socle R[X] = ⊥ := by
  have : {p : Ideal R[X] | IsSimpleModule R[X] p} = ∅ := by
    ext p; simpa using not_isSimpleModule_ideal_polynomial p
  rw [Ring.socle_def, this, sSup_empty]

/-- The socle of a power series ring is zero (there are no minimal left ideals at all). -/
theorem socle_powerSeries_eq_bot : Ring.socle R⟦X⟧ = ⊥ := by
  have : {p : Ideal R⟦X⟧ | IsSimpleModule R⟦X⟧ p} = ∅ := by
    ext p; simpa using not_isSimpleModule_ideal_powerSeries p
  rw [Ring.socle_def, this, sSup_empty]

end NoSimple

end DartLean
