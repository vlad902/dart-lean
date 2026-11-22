module

public import DartLean.Slop.Rings.R_101.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_101_units_eq : units R_101 = {x : R_101 | x ≠ 0} := by
  dsimp [units, R_101]
  ext x
  exact isUnit_iff_ne_zero

/-- **`SUBSET_000010` for `RING_000101`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_101_maximalIdeal_eq : IsLocalRing.maximalIdeal R_101 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
