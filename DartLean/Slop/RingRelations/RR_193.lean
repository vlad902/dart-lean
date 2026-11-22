module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_201.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000193`: `RING_000201` (non-IC polynomial ring over an IC ring)
`POLYNOMIAL_RING_OF` `RING_000199` (`M_2(ℍ[X])`). `R_201 := Polynomial R_199` literally. -/
@[dart_ring_rel]
theorem RR_193 : PolynomialRingOf R_201 R_199 := ⟨RingEquiv.refl _⟩

end DartLean
