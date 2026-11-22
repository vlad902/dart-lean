module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_176.Def
public import DartLean.Slop.Rings.R_15.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000085`: `RING_000176` (`T_ω(ℚ)`) `SUBRING_OF` `RING_000015` (the full
linear ring of a countable-dimensional vector space). The inclusion `R_176.toEnd`. -/
@[dart_ring_rel]
theorem RR_85 : SubringOf R_176 R_15 :=
  ⟨R_176.toEnd, R_176.toEnd_injective⟩

end DartLean
