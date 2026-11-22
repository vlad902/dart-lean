module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_147.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000044`: `RING_000145` (the trivial-extension torch ring) `SUBRING_OF`
`RING_000147` (`R_145 × R_145`, the square of a torch ring). The diagonal embedding
`r ↦ (r, r)` is an injective ring homomorphism. -/
@[dart_ring_rel]
theorem RR_44 : ∀ prm : R_144.Param, SubringOf (R_145 prm) (R_147 prm) := fun prm =>
  ⟨RingHom.prod (RingHom.id (R_145 prm)) (RingHom.id (R_145 prm)),
    fun _ _ h => congrArg Prod.fst h⟩

end DartLean
