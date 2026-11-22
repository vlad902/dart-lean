module

public import DartLean.Slop.RingRelations.RR_24

@[expose] public section

universe u

namespace DartLean

/-- `RING_000171` `FULL_CORNER_OF` `RING_000172` (Bergman's rings), for every base field: `R_171` is
the full corner `gR_172g` (`RR_24.fullCornerOf`). Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100002 : ∀ prm : R_171.Param.{u}, FullCornerOf (R_171 prm) (R_172 prm) :=
  RR_24.fullCornerOf

end DartLean
