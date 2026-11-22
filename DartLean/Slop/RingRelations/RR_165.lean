module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_54.Dimension

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000165`: `RING_000069` (`ℤ_(2)`) `IMAGE_OF` `RING_000054` (Clark's uniserial
ring `T(ℤ_(2), ℚ/ℤ_(2))`), via the projection `R_54toR_69 : R_54 → R_69` onto the first
coordinate. -/
@[dart_ring_rel]
theorem RR_165 : ImageOf R_69 R_54 :=
  ⟨R_54toR_69, R_54toR_69_surjective⟩

end DartLean
