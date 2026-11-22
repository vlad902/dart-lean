module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_117.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000127`: `RING_000117` (`ℚ[ℚ]`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_127 : SubringOf R_117 R_174 :=
  subringOf_R_174_of_ratHom (algebraMap ℚ (AddMonoidAlgebra ℚ ℚ))

end DartLean
