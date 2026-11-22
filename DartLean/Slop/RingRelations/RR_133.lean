module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_86.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000133`: `RING_000086` (Bergman's example) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_133 : SubringOf R_86 R_174 :=
  subringOf_R_174_of_ratHom (algebraMap ℚ ↥R_86sub)

end DartLean
