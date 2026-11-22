module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_213.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000218`: `RING_000213` (non-ACCP power-series ring) `POWER_SERIES_OF`
`RING_000212` (ACCP ring with non-ACCP power-series ring). `R_213 prm` is defined literally as
`PowerSeries (R_212 prm)`, so the two are equal on the nose, for every parameter. -/
@[dart_ring_rel]
theorem RR_218 : ∀ prm : R_212.Param, PowerSeriesOf (R_213 prm) (R_212 prm) :=
  fun _ => ⟨RingEquiv.refl _⟩

end DartLean
