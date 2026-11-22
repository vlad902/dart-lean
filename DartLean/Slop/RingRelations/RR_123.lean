module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_98.Def
public import DartLean.Slop.Rings.R_98.Properties

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000123`: `RING_000098` (`ℚ[x_1, …, x_n]`) `SUBRING_OF` `RING_000174` (`RCFM_ω(ℚ)`).
An instance of `subringOf_R_174_of_ratHom`: every countable nontrivial `ℚ`-algebra embeds in
`RCFM_ω(ℚ)` (Mackey's biorthogonal bases, `DartLean/Slop/RingRelations/RCFMEmbedding.lean`). -/
@[dart_ring_rel]
theorem RR_123 : ∀ prm : R_98.Param, SubringOf (R_98 prm) R_174 := fun prm =>
  haveI : Countable (R_98 prm) := P_149_R_98 prm
  subringOf_R_174_of_ratHom (algebraMap ℚ (MvPolynomial (Fin prm.n) ℚ))

end DartLean
