module

public import DartLean.Slop.OreExtension.DifferentialPolynomialDegree

@[expose] public section

namespace DartLean

universe u

namespace DiffPoly

variable {k : Type u} [Ring k] [Nontrivial k] {d : RingDerivation k}

/-! # `x` in `k[x; d]` is regular on both sides and has no one-sided inverse

Degree arguments (`coeff_mul_top`) only. -/

omit [Nontrivial k] in
theorem X_mul_ne_zero {g : DiffPoly d} (hg : g ≠ 0) : X d * g ≠ 0 :=
  mul_ne_zero_of_monic_left (by simpa using monic_X_pow (d := d) 1) hg

omit [Nontrivial k] in
theorem mul_X_ne_zero {g : DiffPoly d} (hg : g ≠ 0) : g * X d ≠ 0 :=
  mul_ne_zero_of_monic_right (by simpa using monic_X_pow (d := d) 1) hg

theorem X_mul_ne_one (h : DiffPoly d) : X d * h ≠ 1 := by
  intro hux
  have hh0 : h ≠ 0 := fun hc => by rw [hc, mul_zero] at hux; exact zero_ne_one hux
  obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hh0
  have hXdeg : DegLe d (X d) 1 := by simpa using degLe_X_pow (d := d) 1
  have hXc : coeff d (X d) 1 = 1 := by simpa using coeff_X_pow_self (d := d) 1
  have key := coeff_mul_top hXdeg hm
  rw [hux, hXc, one_mul] at key
  rw [degLe_iff.mp (monic_one (d := d)).degLe (1 + m) (by omega)] at key
  exact hmne key.symm

theorem mul_X_ne_one (h : DiffPoly d) : h * X d ≠ 1 := by
  intro hux
  have hh0 : h ≠ 0 := fun hc => by rw [hc, zero_mul] at hux; exact zero_ne_one hux
  obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hh0
  have hXdeg : DegLe d (X d) 1 := by simpa using degLe_X_pow (d := d) 1
  have hXc : coeff d (X d) 1 = 1 := by simpa using coeff_X_pow_self (d := d) 1
  have key := coeff_mul_top hm hXdeg
  rw [hux, hXc, mul_one] at key
  rw [degLe_iff.mp (monic_one (d := d)).degLe (m + 1) (by omega)] at key
  exact hmne key.symm

/-- `x^n b x^n ≠ x^n` for `n > 0`. -/
theorem X_pow_mul_mul_X_pow_ne (b : DiffPoly d) {n : ℕ} (hn : 0 < n) :
    X d ^ n * b * X d ^ n ≠ X d ^ n := by
  intro h
  have hXn : Monic d (X d ^ n) n := monic_X_pow n
  by_cases hb : b = 0
  · rw [hb, mul_zero, zero_mul] at h
    have := hXn.coeff_eq_one
    rw [← h] at this
    exact zero_ne_one (α := k) (show (0 : k) = 1 from this)
  · obtain ⟨m, hm, hmne⟩ := exists_degLe_coeff_ne_zero hb
    have h1 := coeff_mul_top hXn.degLe hm
    rw [hXn.coeff_eq_one, one_mul] at h1
    have h2 := coeff_mul_top (degLe_mul hXn.degLe hm) hXn.degLe
    rw [h1, hXn.coeff_eq_one, mul_one, h] at h2
    rw [degLe_iff.mp hXn.degLe (n + m + n) (by omega)] at h2
    exact hmne h2.symm

end DiffPoly

end DartLean
