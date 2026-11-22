module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_12.Def
public import DartLean.Slop.Rings.R_12.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000124`: `RING_000012` (`M_n(ℚ)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_124 : ∀ prm : R_12.Param, SubringOf (R_12 prm) R_174 := fun prm =>
  haveI : Countable (R_12 prm) := P_149_R_12 prm
  subringOf_R_174_of_ratHom (algebraMap ℚ (Matrix (Fin prm.n) (Fin prm.n) ℚ))

end DartLean
