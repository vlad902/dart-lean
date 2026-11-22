module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_35.Def
public import DartLean.Slop.Rings.R_35.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000139`: `RING_000035` (Shepherdson's domain) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_139 : SubringOf R_35 R_174 :=
  haveI : Countable R_35 := P_149_R_35
  haveI : IsDomain R_35 := DartLean.R_35.Norm.isDomain
  subringOf_R_174_of_ratHom (algebraMap ℚ R_35)

end DartLean
