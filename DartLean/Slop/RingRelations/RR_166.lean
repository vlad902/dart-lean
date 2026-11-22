module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_184.Def
public import DartLean.Rings.R_2.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000166`: `RING_000184` (`ℚ[[X]]`) `POWER_SERIES_OF` `RING_000002` (`ℚ`).
`R_184 := PowerSeries ℚ` and `R_2 := Rat` are definitionally the same as `PowerSeries R_2`. -/
@[dart_ring_rel]
theorem RR_166 : PowerSeriesOf R_184 R_2 :=
  ⟨RingEquiv.refl (PowerSeries ℚ)⟩

end DartLean
