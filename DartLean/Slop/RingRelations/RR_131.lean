module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_65.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000131`: `RING_000065` (`ℚ[x,y]_{(x,y)}/(x² - y³)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_131 : SubringOf R_65 R_174 :=
  haveI : Countable R_65 := R_65_countable
  subringOf_R_174_of_ratHom (ι_65.comp (algebraMap ℚ R_89))

end DartLean
