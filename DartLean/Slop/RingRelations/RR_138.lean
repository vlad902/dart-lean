module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_94.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000138`: `RING_000094` (the perfect ring that isn't semiprimary) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_138 : SubringOf R_94 R_174 :=
  subringOf_R_174_of_ratHom (π_94.comp (algebraMap ℚ S_94))

end DartLean
