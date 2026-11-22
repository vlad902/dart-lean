module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_47.Def
public import DartLean.Slop.Rings.R_47.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000132`: `RING_000047` (`ℚ[x^{1/2}, x^{1/4}, …]/(x)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_132 : SubringOf R_47 R_174 :=
  haveI : Countable R_47 := P_149_R_47
  subringOf_R_174_of_ratHom (π_47.comp (algebraMap ℚ S_47))

end DartLean
