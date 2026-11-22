module

public import DartLean.Slop.Rings.R_4.Def
public import DartLean.Ring
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_4_jacobson_eq : Ring.jacobson R_4 = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_4_units_eq : units R_4 = {x : R_4 | x ≠ 0} := by
  dsimp [units, R_4]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_4_zeroDivisors_eq : zeroDivisors R_4 = {0} := by
  dsimp [R_4, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_4_idempotents_eq : idempotents R_4 = {0, 1} := by
  dsimp [R_4, idempotents]
  ext x
  simp

@[dart_ring_fact]
theorem R_4_nilpotents_eq : nilpotents R_4 = {0} := by
  dsimp [R_4, nilpotents]
  ext x
  simp

/-- **`SUBSET_000010` for `RING_000004`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_4_maximalIdeal_eq : IsLocalRing.maximalIdeal R_4 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
