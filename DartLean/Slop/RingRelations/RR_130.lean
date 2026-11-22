module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_89.Def
public import DartLean.Slop.Rings.R_89.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000130`: `RING_000089` (`ℚ[x,y]/(x² - y³)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_130 : SubringOf R_89 R_174 :=
  haveI : Countable R_89 := P_149_R_89
  subringOf_R_174_of_ratHom (algebraMap ℚ R_89)

end DartLean
