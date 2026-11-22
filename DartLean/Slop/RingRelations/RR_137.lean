module

public import DartLean.Slop.RingRelations.RCFMEmbedding
public import DartLean.Slop.Rings.R_62.Def

@[expose] public section

namespace DartLean

/-- `RINGRELATION_000137`: `RING_000062` (the perfect non-Artinian ring `T(ℚ, V)`) `SUBRING_OF`
`RING_000174` (`RCFM_ω(ℚ)`).

`R_62` is countable (`dim V = ℵ₀`), so it embeds via `subringOf_R_174_of_ratHom`. -/
@[dart_ring_rel]
theorem RR_137 : ∀ prm : R_62.Param.{u}, SubringOf (R_62 prm) R_174 := by
  intro prm
  have : Countable (R_62 prm) := inferInstanceAs (Countable (ℚ × prm.V))
  exact subringOf_R_174_of_ratHom (TrivSqZeroExt.inlHom ℚ prm.V)

end DartLean
