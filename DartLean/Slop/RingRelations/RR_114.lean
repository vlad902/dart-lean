module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_34.Def
public import DartLean.Rings.R_6.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000114`: `RING_000034` (`ℤ[(1+√-19)/2]`) `IMAGE_OF` `RING_000006` (`ℤ[x]`).
`R_34 := AdjoinRoot R_34_poly` is literally a quotient of `ℤ[X]`, via `AdjoinRoot.mk`. -/
@[dart_ring_rel]
theorem RR_114 : ImageOf R_34 R_6 :=
  ⟨AdjoinRoot.mk R_34_poly, AdjoinRoot.mk_surjective⟩

end DartLean
