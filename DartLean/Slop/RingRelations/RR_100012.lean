module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_27.Def
public import DartLean.Slop.Rings.R_3.Def

@[expose] public section

namespace DartLean

/-- `RING_000027` (`ℝ[[X]]`) `POWER_SERIES_OF` `RING_000003` (`ℝ`). `R_27 := PowerSeries ℝ` and
`R_3 := Real` are definitionally the same as `PowerSeries R_3`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100012 : PowerSeriesOf R_27 R_3 :=
  ⟨RingEquiv.refl (PowerSeries ℝ)⟩

end DartLean
