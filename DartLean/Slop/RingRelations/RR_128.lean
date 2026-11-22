module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_116.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000128`: `RING_000116` (`ℚ[x,y,z]/(xz,yz)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_128 : SubringOf R_116 R_174 :=
  haveI : Countable R_116 := R_116_countable
  subringOf_R_174_of_ratHom (algebraMap ℚ R_116)

end DartLean
