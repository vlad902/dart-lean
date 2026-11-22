module

public import DartLean.Slop.Fields.OrderedFieldProperties
public import DartLean.Rings.R_2.Def
public import DartLean.Slop.CommutativeAlgebra.SquareInFractionRing

@[expose] public section

/-! # `R_2`: ring-property facts

Proofs of `P_m` facts about `R_2` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- `ℚ` is an ordered field. -/
@[dart_ring_property]
theorem P_58_R_2 : P_58 R_2 := P_58_of_isStrictOrderedRing ℚ

end

section

/-- `ℚ` is not a Pythagorean field (DART: "`1` is a square but `1 + 1` is not"): `1 * 1 + 1 * 1 = 2`
and `2` is not a square in `ℚ`. -/
@[dart_ring_property]
theorem not_P_59_R_2 : ¬ P_59 R_2 := by
  refine not_P_59_of_ne_mul_self (R := R_2) 1 1 fun z hz => ?_
  have hz' : (z : ℚ) * z = 2 := by
    have h : (1 : ℚ) * 1 + 1 * 1 = z * z := hz
    rw [← h]; norm_num
  exact rat_mul_self_ne_two z hz'

end

end DartLean
