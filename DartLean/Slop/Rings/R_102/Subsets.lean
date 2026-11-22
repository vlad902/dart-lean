module

public import DartLean.Slop.Rings.R_102.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_102_jacobson_eq : Ring.jacobson R_102 = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_102_units_eq : units R_102 = {x : R_102 | x ≠ 0} := by
  dsimp [R_102, units]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_102_zeroDivisors_eq : zeroDivisors R_102 = {0} := by
  dsimp [R_102, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_102_idempotents_eq : idempotents R_102 = {0, 1} := by
  dsimp [R_102, idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_102_nilpotents_eq : nilpotents R_102 = {0} := by
  dsimp [R_102, nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- **`SUBSET_000010` for `RING_000102`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_102_maximalIdeal_eq : IsLocalRing.maximalIdeal R_102 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
