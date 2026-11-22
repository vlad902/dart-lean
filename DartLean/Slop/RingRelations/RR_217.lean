module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_215.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000217`: `RING_000215` (non-ACCP polynomial ring) `POLYNOMIAL_RING_OF`
`RING_000214` (ACCP ring with non-ACCP polynomial ring). `R_215 prm` is defined literally as
`Polynomial (R_214 prm)`, so the two are equal on the nose, for every parameter. -/
@[dart_ring_rel]
theorem RR_217 : ∀ prm : R_214.Param, PolynomialRingOf (R_215 prm) (R_214 prm) :=
  fun _ => ⟨RingEquiv.refl _⟩

end DartLean
