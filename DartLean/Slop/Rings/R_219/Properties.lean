module

public import DartLean.Slop.Fields.OrderedFieldProperties
public import DartLean.Slop.Rings.R_219.Def
public import Mathlib.FieldTheory.RatFunc.Degree
public import DartLean.RingProperties.P_59.Def

@[expose] public section

/-! # `R_219`: ring-property facts

Proofs of `P_m` facts about `R_219` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`𝔽₂(x)` is not quadratically closed (`PROP_000057`)**: `x` has `intDegree` `1`, while every
nonzero square has even `intDegree` (`RatFunc.intDegree_mul`). -/
@[dart_ring_property]
theorem not_P_57_R_219 : ¬ P_57 R_219 := by
  refine not_P_57_of_ne_mul_self (R := R_219) RatFunc.X fun y hy => ?_
  have hy' : (RatFunc.X : RatFunc (ZMod 2)) = y * y := hy
  have hy0 : (y : RatFunc (ZMod 2)) ≠ 0 := by
    rintro rfl
    exact RatFunc.X_ne_zero (by simpa using hy')
  have hdeg := RatFunc.intDegree_mul hy0 hy0
  rw [← hy', RatFunc.intDegree_X] at hdeg
  omega

end

section

/-- **`RING_000219` is not an ordered field (`PROP_000058`)**: in characteristic `2`,
`1 * 1 = -1`, and no ordered field has a square root of `-1`. -/
@[dart_ring_property]
theorem not_P_58_R_219 : ¬ P_58 R_219 :=
  not_P_58_of_mul_self_eq_neg_natCast (i := (1 : R_219)) (n := 1) one_ne_zero (by
    have h2 : (2 : R_219) = 0 := CharTwo.two_eq_zero
    push_cast
    linear_combination h2)

end

section

/-- **`PROP_000059` ("Pythagorean field") holds for `RING_000219 = 𝔽₂(x)`**: in characteristic
`2`, `x * x + y * y = (x + y) * (x + y)`, so every sum of two squares is a square. -/
@[dart_ring_property]
theorem P_59_R_219 : P_59 R_219 := by
  refine ⟨Field.toIsField R_219, fun x y => ⟨x + y, ?_⟩⟩
  have h2 : (2 : R_219) = 0 := CharTwo.two_eq_zero
  linear_combination (-(x * y)) * h2

end

end DartLean
