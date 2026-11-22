module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_55.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000046`: `RING_000001` (ℤ) `SUBRING_OF` `RING_000055` (ℤ_S). -/
@[dart_ring_rel]
theorem RR_46 : SubringOf R_1 R_55 :=
  ⟨algebraMap ℤ R_55, R_55_algebraMap_injective⟩

end DartLean
