module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_128.Loc
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000151`: `RING_000128` (Akizuki's counterexample) `SUBRING_OF` `RING_000084`
(ℤ_2), for every choice of admissible parameter sequence. `R_128.emb` is the embedding of
`R_128 prm = C_M` into its ambient `ℤ_2` (`DartLean/Slop/Rings/R_128/Loc.lean`), injective by
`R_128.emb_injective`. -/
@[dart_ring_rel]
theorem RR_151 : ∀ prm : R_128.Param, SubringOf (R_128 prm) R_84 :=
  fun prm => ⟨R_128.emb prm, R_128.emb_injective prm⟩

end DartLean
