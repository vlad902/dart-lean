module

public import DartLean.Slop.Framework.SubringOfEnd
public import DartLean.Slop.Rings.R_62.Def

@[expose] public section

namespace DartLean

universe u

noncomputable section

/-- `RINGRELATION_000436`: `RING_000062` (`T(ℚ, V)`, `dim V = ℵ₀`) `SUBRING_OF` `RING_000015`
(`End_ℚ(ℚ^(ℕ))`), for every parameter: `T(ℚ, V)` is a nontrivial countable `ℚ`-algebra, so its
regular representation is faithful on a `ℚ`-space of dimension `ℵ₀`. -/
@[dart_ring_rel]
theorem RR_436 (prm : R_62.Param.{u}) : SubringOf (R_62 prm) R_15 := by
  obtain ⟨_⟩ : Nonempty (Algebra ℚ (R_62 prm)) :=
    ⟨inferInstanceAs (Algebra ℚ (TrivSqZeroExt ℚ prm.V))⟩
  have : Countable (R_62 prm) := inferInstanceAs (Countable (ℚ × prm.V))
  exact SubringOfEnd.subringOf_R_15 (R_62 prm)

end

end DartLean
