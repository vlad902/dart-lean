module

public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.Rings.R_217.P_163

@[expose] public section

namespace DartLean

/-! # `RING_000217` is anti-automorphic, so its two sides always agree

`R_217 = T_2(𝔽_2)` is involutive (`P_163_R_217`: reflection in the antidiagonal), hence
anti-automorphic, hence every `RingProperty` takes the same value on `R_217` and `R_217ᵐᵒᵖ`.
This is DART's own *"(symmetry)"* reason for the right cells of every chiral property of this
ring, and it is what lets each of the chiral facts below be proved on the left only. -/

/-- `RING_000217` is anti-automorphic (`PROP_000162`). -/
@[dart_ring_property]
theorem P_162_R_217 : P_162 R_217 := T_496 P_163_R_217

/-- **Every `RingProperty` has the same truth value on both sides of `RING_000217`.** -/
theorem R_217_left_iff_right (P : RingProperty.{0}) : P.left R_217 ↔ P.right R_217 :=
  RingProperty.left_iff_right_of_antiAutomorphic P_162_R_217

end DartLean
