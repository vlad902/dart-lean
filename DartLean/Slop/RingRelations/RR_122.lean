module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_101.Def
public import DartLean.Slop.Rings.R_101.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000122`: `RING_000101` (`ℚ(x)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_122 : SubringOf R_101 R_174 :=
  haveI : Countable R_101 := P_149_R_101
  subringOf_R_174_of_ratHom (algebraMap ℚ (RatFunc ℚ) : ℚ →+* RatFunc ℚ)

end DartLean
