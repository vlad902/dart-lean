module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_20.Def
public import DartLean.Slop.Rings.R_20.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000126`: `RING_000020` (the triangular ring `[[ℚ, k], [0, k]]`, `k` constructible) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_126 : SubringOf R_20 R_174 :=
  haveI : Countable R_20 := P_149_R_20
  subringOf_R_174_of_ratHom
    ((TrivSqZeroExt.inlHom (ℚ × R_17) (TriBimod ℚ R_17 R_17)).comp
      ((RingHom.id ℚ).prod (Rat.castHom R_17)))

end DartLean
