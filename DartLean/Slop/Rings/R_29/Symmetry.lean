module

public import DartLean.Slop.Framework.AntiAutomorphic
public import DartLean.Slop.RingTheorems.T_496
public import DartLean.Slop.Rings.R_29.P_163

@[expose] public section

namespace DartLean

/-- **Every `RingProperty` has the same truth value on both sides of `RING_000029`.**  The
antidiagonal flip is an anti-automorphism `R_29 ≃+* R_29ᵐᵒᵖ` (`T_496` applied to the involution
`P_163_R_29`), and a `RingProperty` transports
along any ring isomorphism, so `.left` and `.right` coincide.  This is DART's own reason
*"(symmetry) isomorphic to its opposite ring"* for the right cells of `RING_000029`. -/
theorem R_29_left_iff_right (P : RingProperty.{0}) : P.left R_29 ↔ P.right R_29 :=
  RingProperty.left_iff_right_of_antiAutomorphic (T_496 P_163_R_29)

end DartLean
