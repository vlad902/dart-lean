module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_22.NormalForm

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000038`: `RING_000006` (`ℤ[x]`) `SUBRING_OF` `RING_000022`
(`ℤ⟨x,y⟩/(y², yx)`). The evaluation `R_22.evalx : ℤ[X] → R_22`, `X ↦ x`, is split by
`R_22.pi` (`R_22.pi_evalx`), hence injective. -/
@[dart_ring_rel]
theorem RR_38 : SubringOf R_6 R_22 :=
  ⟨R_22.evalx, fun p q h => by
    have := congrArg R_22.pi h
    rwa [R_22.pi_evalx, R_22.pi_evalx] at this⟩

end DartLean
