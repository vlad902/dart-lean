module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_90.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000129`: `RING_000090` (`ℚ[x,y]/(x², xy)`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_129 : SubringOf R_90 R_174 :=
  haveI : Countable R_90 := R_90_countable
  subringOf_R_174_of_ratHom (π_90.comp (algebraMap ℚ (MvPolynomial (Fin 2) ℚ)))

end DartLean
