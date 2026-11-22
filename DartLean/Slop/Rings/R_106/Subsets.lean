module

public import DartLean.Slop.Rings.R_106.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_106_units_eq : units R_106 = {x : R_106 | x ≠ 0} := by
  dsimp [units, R_106]
  ext x
  exact isUnit_iff_ne_zero

/-- **`SUBSET_000010` for `RING_000106`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_106_maximalIdeal_eq : IsLocalRing.maximalIdeal R_106 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
