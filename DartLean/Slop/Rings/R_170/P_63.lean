module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_170.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

/-- DART records `PROP_000063` (Artinian) as **true on the left** for `RING_0000170`, deduced
there from quasi-Frobenius.  Here it is immediate: the ring is finite (`P_43`), and a finite
ring is left Artinian. -/
@[dart_ring_property]
theorem P_63_left_R_170 : P_63.left R_170 := inferInstanceAs (IsArtinianRing R_170)

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_170ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_170 : P_63.right R_170 := by
  have : Finite R_170ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_170ᵐᵒᵖ)

end DartLean
