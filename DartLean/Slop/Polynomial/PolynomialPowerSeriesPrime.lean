module

public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

namespace DartLean

open Polynomial PowerSeries

/-! # Primeness and semiprimeness pass to `R[X]` and `R⟦X⟧`

Both facts are classical and both come from the *same* one-line observation, applied at the top
of a polynomial and at the bottom of a power series: if `p` has no coefficients above degree `n`
and `q` none above degree `m`, then `(p*q).coeff (n+m) = p.coeff n * q.coeff m` — every other
term of the convolution has one factor out of range; dually, if `p` has no coefficients below
index `n` and `q` none below `m`, the same formula holds for power series.

Feeding `r ↦ f * C r * g` through this gives `lc f * r * lc g = 0` (resp.
`coeff n f * r * coeff m g = 0` at the orders `n`, `m`), so the elementwise prime condition
`a R b = 0 → a = 0 ∨ b = 0` upstairs follows from the same condition downstairs; `f = g` gives
the semiprime statement. No Amitsur-style radical theory and no commutativity is needed.

References: Lam, *A First Course in Noncommutative Rings*, 2nd ed., §10 (the polynomial case,
`R[X]` prime ⟺ `R` prime and `R[X]` semiprime ⟺ `R` semiprime); the power-series case is the same
argument read at the order instead of the degree.

Used by `RingProperties/P_9/Meta.lean` (`MP_12_P_9`, `MP_14_P_9`) and
`RingProperties/P_11/Meta.lean` (`MP_12_P_11`, `MP_14_P_11`).
`MP_12`/`MP_14` infrastructure. -/

section Coeff

variable {R : Type*} [Semiring R]

/-- Bottom-coefficient rule: if `p` vanishes below index `n` and `q` below index `m`, the
`(n+m)`-th coefficient of `p * q` is `coeff n p * coeff m q`. -/
theorem powerSeries_coeff_mul_of_lt_eq_zero {p q : R⟦X⟧} {n m : ℕ}
    (hp : ∀ i < n, coeff i p = 0) (hq : ∀ j < m, coeff j q = 0) :
    coeff (n + m) (p * q) = coeff n p * coeff m q := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_single (n, m) ?_ ?_
  · rintro ⟨i, j⟩ hij hne
    rw [Finset.mem_antidiagonal] at hij
    have hi : i ≠ n := by
      rintro rfl
      have hj : j = m := by omega
      exact hne (by rw [hj])
    rcases lt_or_gt_of_ne hi with h | h
    · rw [hp i h, zero_mul]
    · have hj : j < m := by omega
      rw [hq j hj, mul_zero]
  · intro h
    simp [Finset.mem_antidiagonal] at h

end Coeff

section Transfer

variable {R : Type*} [Ring R]

/-- **`R` prime ⟹ `R[X]` prime**, in the elementwise formulation used by `P_9`. -/
theorem prime_polynomial
    (h : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∀ f g : R[X], (∀ r : R[X], f * r * g = 0) → f = 0 ∨ g = 0 := by
  intro f g hfg
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hf, hg⟩ := hc
  have key : ∀ r : R, f.leadingCoeff * r * g.leadingCoeff = 0 := by
    intro r
    have hdeg : (f * Polynomial.C r).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have h0 : (f * Polynomial.C r * g).coeff (f.natDegree + g.natDegree) = 0 := by
      rw [hfg (Polynomial.C r)]; simp
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg (le_refl g.natDegree),
      Polynomial.coeff_mul_C] at h0
    exact h0
  rcases h _ _ key with h1 | h1
  · exact hf (Polynomial.leadingCoeff_eq_zero.mp h1)
  · exact hg (Polynomial.leadingCoeff_eq_zero.mp h1)

/-- **`R` semiprime ⟹ `R[X]` semiprime**, in the elementwise formulation used by `P_11`. -/
theorem semiprime_polynomial
    (h : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) :
    ∀ f : R[X], (∀ r : R[X], f * r * f = 0) → f = 0 := by
  intro f hff
  by_contra hf
  have key : ∀ r : R, f.leadingCoeff * r * f.leadingCoeff = 0 := by
    intro r
    have hdeg : (f * Polynomial.C r).natDegree ≤ f.natDegree :=
      Polynomial.natDegree_mul_le.trans (by simp)
    have h0 : (f * Polynomial.C r * f).coeff (f.natDegree + f.natDegree) = 0 := by
      rw [hff (Polynomial.C r)]; simp
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hdeg (le_refl f.natDegree),
      Polynomial.coeff_mul_C] at h0
    exact h0
  exact hf (Polynomial.leadingCoeff_eq_zero.mp (h _ key))

/-- The least index at which a nonzero power series is nonzero exists. -/
private theorem exists_coeff_ne_zero {f : R⟦X⟧} (hf : f ≠ 0) : ∃ n, coeff n f ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  exact hf (PowerSeries.ext fun n => by simp [hn n])

/-- **`R` prime ⟹ `R⟦X⟧` prime**, in the elementwise formulation used by `P_9`. -/
theorem prime_powerSeries
    (h : ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0) :
    ∀ f g : R⟦X⟧, (∀ r : R⟦X⟧, f * r * g = 0) → f = 0 ∨ g = 0 := by
  classical
  intro f g hfg
  by_contra hc
  rw [not_or] at hc
  obtain ⟨hf, hg⟩ := hc
  have hf' := exists_coeff_ne_zero hf
  have hg' := exists_coeff_ne_zero hg
  have hpn : ∀ i < Nat.find hf', coeff i f = 0 := fun i hi => not_not.mp (Nat.find_min hf' hi)
  have hpm : ∀ j < Nat.find hg', coeff j g = 0 := fun j hj => not_not.mp (Nat.find_min hg' hj)
  have key : ∀ r : R, coeff (Nat.find hf') f * r * coeff (Nat.find hg') g = 0 := by
    intro r
    have hlow : ∀ i < Nat.find hf', coeff i (f * PowerSeries.C r) = 0 := by
      intro i hi
      rw [PowerSeries.coeff_mul_C, hpn i hi, zero_mul]
    have h0 : coeff (Nat.find hf' + Nat.find hg') (f * PowerSeries.C r * g) = 0 := by
      rw [hfg (PowerSeries.C r)]; simp
    rw [powerSeries_coeff_mul_of_lt_eq_zero hlow hpm, PowerSeries.coeff_mul_C] at h0
    exact h0
  rcases h _ _ key with h1 | h1
  · exact (Nat.find_spec hf') h1
  · exact (Nat.find_spec hg') h1

/-- **`R` semiprime ⟹ `R⟦X⟧` semiprime**, in the elementwise formulation used by `P_11`. -/
theorem semiprime_powerSeries
    (h : ∀ a : R, (∀ r : R, a * r * a = 0) → a = 0) :
    ∀ f : R⟦X⟧, (∀ r : R⟦X⟧, f * r * f = 0) → f = 0 := by
  classical
  intro f hff
  by_contra hf
  have hf' := exists_coeff_ne_zero hf
  have hpn : ∀ i < Nat.find hf', coeff i f = 0 := fun i hi => not_not.mp (Nat.find_min hf' hi)
  have key : ∀ r : R, coeff (Nat.find hf') f * r * coeff (Nat.find hf') f = 0 := by
    intro r
    have hlow : ∀ i < Nat.find hf', coeff i (f * PowerSeries.C r) = 0 := by
      intro i hi
      rw [PowerSeries.coeff_mul_C, hpn i hi, zero_mul]
    have h0 : coeff (Nat.find hf' + Nat.find hf') (f * PowerSeries.C r * f) = 0 := by
      rw [hff (PowerSeries.C r)]; simp
    rw [powerSeries_coeff_mul_of_lt_eq_zero hlow hpn, PowerSeries.coeff_mul_C] at h0
    exact h0
  exact (Nat.find_spec hf') (h _ key)

end Transfer

end DartLean
