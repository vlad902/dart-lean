module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_149.Def
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

universe u

namespace DartLean

/-! # `T_100455` — cardinality `ℵ₀` means countable and infinite

DaRT records the cardinality `DIM_000003` and the properties `PROP_000149` (countable) and
`PROP_000043` (finite) as independent columns, and no rule connects them.  The connection is the
definitions unfolded (`#R = ℵ₀ ↔ Countable R ∧ Infinite R`), so there is no citation. -/

variable {R : Type u} [Ring R]

/-- **T_100455**: a ring has cardinality `ℵ₀` iff it is countable (`PROP_000149`) and not finite
(`PROP_000043`). -/
@[dart_ring_theorem]
theorem T_100455 : Cardinal.mk R = Cardinal.aleph0 ↔ P_149 R ∧ ¬ P_43 R := by
  change _ ↔ Countable R ∧ ¬ Finite R
  rw [not_finite_iff_infinite, ← Cardinal.mk_le_aleph0_iff, Cardinal.infinite_iff,
    le_antisymm_iff]

end DartLean
