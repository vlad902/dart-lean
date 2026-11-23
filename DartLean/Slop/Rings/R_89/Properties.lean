module

public import DartLean.Slop.Rings.R_89.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Framework.CountabilityTools
public import DartLean.RingProperties.P_64.Def
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial

@[expose] public section

/-! # `R_89`: ring-property facts

Proofs of `P_m` facts about `R_89` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000064` (Noetherian) on the left for `RING_000089`.** -/
@[dart_ring_property]
theorem P_64_left_R_89 : P_64.left R_89 := by
  dsimp [P_64]
  infer_instance

end

section

/-- DART records `PROP_000149` (countable) as **true** for `RING_000089` (`ℚ[x,y]/(x²-y³)`):
it is modelled as a subalgebra of the countable ring `ℚ[t]`. -/
@[dart_ring_property]
theorem P_149_R_89 : P_149 R_89 := by
  dsimp [P_149]
  infer_instance

end

end DartLean
