module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_66.Def
public import DartLean.Slop.Rings.R_66.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000120`: `RING_000066` (the first Weyl algebra) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_120 : SubringOf R_66 R_174 :=
  haveI : Countable R_66 := P_149_R_66
  subringOf_R_174_of_ratHom (algebraMap ℚ R_66)

end DartLean
