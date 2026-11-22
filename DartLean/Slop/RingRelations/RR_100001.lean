module

public import DartLean.Slop.Rings.R_220.ImageZ2
public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RING_000084` (`ℤ₂`) `IMAGE_OF` `RING_000220` (the necklace ring), via `R_220.toZ2`; it carries `¬ PROP_000125` (Jacobson)
to `R_220` through `MP_4_P_125`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100001 : ImageOf R_84 R_220 :=
  ⟨R_220.toZ2, R_220.toZ2_surjective⟩

end DartLean
