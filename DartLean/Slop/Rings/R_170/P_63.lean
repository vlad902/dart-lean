module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_170.Def
public import Mathlib.RingTheory.HopkinsLevitzki

@[expose] public section

namespace DartLean

/-- The same **on the right** (`P_63.right R = IsArtinianRing Rᵐᵒᵖ`): `R_170ᵐᵒᵖ` is finite too. -/
@[dart_ring_property]
theorem P_63_right_R_170 : P_63.right R_170 := by
  have : Finite R_170ᵐᵒᵖ := Finite.of_equiv _ MulOpposite.opEquiv
  exact inferInstanceAs (IsArtinianRing R_170ᵐᵒᵖ)

end DartLean
