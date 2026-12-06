module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_223.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000237`: `RING_000223` `POWER_SERIES_OF` `RING_000222`.  `R_223` is by
definition `PowerSeries R_222`. -/
@[dart_ring_rel]
theorem RR_237 : PowerSeriesOf R_223 R_222 :=
  ⟨RingEquiv.refl (PowerSeries R_222)⟩

end DartLean
