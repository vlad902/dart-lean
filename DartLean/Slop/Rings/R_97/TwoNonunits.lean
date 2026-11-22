module

public import Mathlib.Algebra.CharP.Algebra
public import DartLean.Slop.Rings.R_69.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.NumberTheory.Padics.PadicIntegers

@[expose] public section

namespace DartLean

/-! ## `2` is a nonzero nonunit in the diagonal entries of `RING_000097`

`R_69 = ℤ_(2)` and `ℤ_[2]` are the diagonal rings of the triangular ring `R_97`; in both, `2` is
nonzero and not a unit.  These are the facts the left/right regularity witnesses
`[[2, 0], [0, 1]]` and `[[1, 0], [0, 2]]` of `R_97` rely on. -/

/-- `2` is not a unit of `ℤ_(2)`: it lies in the prime `(2)` that was inverted around. -/
theorem R_69_two_not_isUnit : ¬ IsUnit (2 : R_69) := by
  have hmap : (algebraMap ℤ R_69) (2 : ℤ) = (2 : R_69) := map_ofNat _ 2
  rw [← hmap, IsLocalization.AtPrime.isUnit_to_map_iff R_69 m_69 (2 : ℤ)]
  intro h
  exact h (Ideal.mem_span_singleton_self (2 : ℤ))

theorem R_69_two_ne_zero : (2 : R_69) ≠ 0 := by
  have : CharZero R_69 := charZero_of_injective_algebraMap R_69_algebraMap_injective
  exact two_ne_zero

/-- `2` is not a unit of `ℤ_[2]`. -/
theorem padic_two_not_isUnit : ¬ IsUnit (2 : ℤ_[2]) := by
  intro h
  rw [PadicInt.isUnit_iff] at h
  have h2 : ((2 : ℤ) : ℤ_[2]) = (2 : ℤ_[2]) := by push_cast; ring
  have hlt : ‖((2 : ℤ) : ℤ_[2])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]
    norm_num
  rw [h2, h] at hlt
  exact lt_irrefl 1 hlt

theorem padic_two_ne_zero : (2 : ℤ_[2]) ≠ 0 := two_ne_zero

end DartLean
