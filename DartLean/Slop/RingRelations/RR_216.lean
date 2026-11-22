module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_211.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000216`: `RING_000211` (non-atomic polynomial ring) `POLYNOMIAL_RING_OF`
`RING_000210` (atomic domain with nonatomic polynomial ring). `R_211 prm` is defined literally as
`Polynomial (R_210 prm)`, so the two are equal on the nose, for every parameter. -/
@[dart_ring_rel]
theorem RR_216 : ∀ prm : R_210.Param, PolynomialRingOf (R_211 prm) (R_210 prm) :=
  fun _ => ⟨RingEquiv.refl _⟩

end DartLean
