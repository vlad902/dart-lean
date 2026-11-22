module

public import DartLean.Slop.Rings.R_18.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Rat.Floor
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_18_jacobson_eq : Ring.jacobson R_18 = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_18_units_eq : units R_18 = {x : R_18 | x ≠ 0} := by
  dsimp [units, R_18]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_18_zeroDivisors_eq : zeroDivisors R_18 = {0} := by
  dsimp [R_18, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_18_idempotents_eq : idempotents R_18 = {0, 1} := by
  dsimp [R_18, idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_18_nilpotents_eq : nilpotents R_18 = {0} := by
  dsimp [R_18, nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- **`SUBSET_000010` for `RING_000018`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_18_maximalIdeal_eq : IsLocalRing.maximalIdeal R_18 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
