module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_22.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000105`: `RING_000006` (`ℤ[x]`) `IMAGE_OF` `RING_000022` (`ℤ⟨x,y⟩/(y², yx)`).
The surjection `R_22.pi : x ↦ X, y ↦ 0`. -/
@[dart_ring_rel]
theorem RR_105 : ImageOf R_6 R_22 := ⟨R_22.pi, R_22.pi_surjective⟩

end DartLean
