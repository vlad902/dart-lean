module

public import DartLean.RingProperties.P_36.Def
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-! # Non-units multiplying to zero give a symmetric ring

`P_36_of_nonunit_mul_nonunit`: non-units multiply to 0 (e.g. local, 𝔪² = 0) ⟹ symmetric.
-/

@[expose] public section

namespace DartLean

/-- **Symmetric (`PROP_000036`) from "non-units multiply to zero"**: if the product of any two
non-units is `0` (e.g. a local ring whose maximal ideal squares to zero), the ring is symmetric.

If `a b c = 0`: when `a` is a unit, `b c = 0`, and then either `b` or `c` is `0` (if one of them is a
unit) or `c b = 0` (both non-units). When `a` is not a unit, `a c = 0` if `c` is not a unit; if `c`
is a unit then `c b` is a unit iff `b` is, so `a (c b) = 0` when `b` is not a unit, and `a = 0`
when `b` is. -/
theorem P_36_of_nonunit_mul_nonunit {R : Type*} [Ring R]
    (h : ∀ x y : R, ¬ IsUnit x → ¬ IsUnit y → x * y = 0) : P_36 R := by
  intro a b c habc
  by_cases ha : IsUnit a
  · have hbc : b * c = 0 := ha.mul_right_eq_zero.mp (by rw [← mul_assoc]; exact habc)
    by_cases hb : IsUnit b
    · rw [hb.mul_right_eq_zero.mp hbc, mul_zero, zero_mul]
    by_cases hc : IsUnit c
    · rw [hc.mul_left_eq_zero.mp hbc, mul_zero]
    · rw [mul_assoc, h c b hc hb, mul_zero]
  · by_cases hc : IsUnit c
    · by_cases hb : IsUnit b
      · have ha0 : a = 0 := (hb.mul hc).mul_left_eq_zero.mp (by rw [← mul_assoc]; exact habc)
        rw [ha0, zero_mul, zero_mul]
      · have hcb : ¬ IsUnit (c * b) := fun hu => hb (by
          obtain ⟨u, hu⟩ := hc
          have : b = ↑u⁻¹ * (c * b) := by rw [← hu, ← mul_assoc, Units.inv_mul, one_mul]
          rw [this]
          exact (Units.isUnit _).mul ‹IsUnit (c * b)›)
        rw [mul_assoc, h a (c * b) ha hcb]
    · rw [h a c ha hc, zero_mul]

end DartLean
