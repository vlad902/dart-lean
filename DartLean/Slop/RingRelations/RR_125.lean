module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Slop.Rings.R_18.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000125`: `RING_000018` (the field of algebraic numbers) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_125 : SubringOf R_18 R_174 :=
  haveI : Countable R_18 := P_149_R_18
  subringOf_R_174_of_ratHom (algebraMap ℚ (AlgebraicClosure ℚ))

end DartLean
