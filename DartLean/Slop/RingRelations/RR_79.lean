module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_174.Def
public import DartLean.Slop.Rings.R_15.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000079`: `RING_000174` (`RCFM_ω(ℚ)`) `SUBRING_OF` `RING_000015` (the full
linear ring of a countable-dimensional vector space). The inclusion `R_174.toEnd`. -/
@[dart_ring_rel]
theorem RR_79 : SubringOf R_174 R_15 :=
  ⟨R_174.toEnd, R_174.toEnd_injective⟩

end DartLean
