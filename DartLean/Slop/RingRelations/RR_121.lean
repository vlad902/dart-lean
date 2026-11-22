module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_61.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000121`: `RING_000061` (`ℚ[X,Y]_{(X,Y)}`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_121 : SubringOf R_61 R_174 :=
  subringOf_R_174_of_ratHom ((algebraMap Q2_61 R_61).comp (algebraMap ℚ Q2_61))

end DartLean
