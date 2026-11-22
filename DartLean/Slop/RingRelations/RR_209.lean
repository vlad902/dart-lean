module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_90.Def
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000209`: `RING_000090` (`ℚ[x,y]/(x²,xy)`) `IMAGE_OF` `RING_000207` (`ℚ[x,y]`).
The residue map `π_90`. -/
@[dart_ring_rel]
theorem RR_209 : ImageOf R_90 R_207 :=
  ⟨π_90, π_90_surjective⟩

end DartLean
