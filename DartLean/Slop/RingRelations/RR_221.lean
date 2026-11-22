module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_220.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000221`: `RING_000001` (`ℤ`) `IMAGE_OF` `RING_000220` (the necklace ring of
`ℤ`). DaRT's note: the ghost map composed with a projection onto one coordinate maps onto `ℤ`;
here the coordinate is `ψ 1`. -/
@[dart_ring_rel]
theorem RR_221 : ImageOf R_1 R_220 :=
  ⟨R_220.ψ 1, R_220.ψ_surjective 1⟩

end DartLean
