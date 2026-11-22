module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_7.Def
public import DartLean.Rings.R_2.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000167`: `RING_000007` (`ℚ[x]`) `POLYNOMIAL_RING_OF` `RING_000002` (`ℚ`).
`R_7 := Polynomial ℚ` and `R_2 := Rat` are definitionally the same as `Polynomial R_2`. -/
@[dart_ring_rel]
theorem RR_167 : PolynomialRingOf R_7 R_2 :=
  ⟨RingEquiv.refl (Polynomial ℚ)⟩

end DartLean
