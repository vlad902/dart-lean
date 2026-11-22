module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_221.Coord

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000226`: `RING_000001` (`ℤ`) `IMAGE_OF` `RING_000221` (periodic integer
sequences), via evaluation at coordinate `0` (constant sequences are periodic). -/
@[dart_ring_rel]
theorem RR_226 : ImageOf R_1 R_221 :=
  ⟨R_221.ev 0, R_221.ev_surjective 0⟩

end DartLean
