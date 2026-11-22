module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_1.Def
public import DartLean.Slop.Rings.R_220.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000222`: `RING_000001` (`ℤ`) `SUBRING_OF` `RING_000220`, as the elements
`(m, 0, 0, …)`: the unique ring map `ℤ → R_220`, which `ψ 1` splits. -/
@[dart_ring_rel]
theorem RR_222 : SubringOf R_1 R_220 :=
  ⟨Int.castRingHom R_220, fun (a b : ℤ) h ↦ by
    have := congrArg (R_220.ψ 1) h
    rwa [Int.coe_castRingHom, map_intCast, map_intCast] at this⟩

end DartLean
