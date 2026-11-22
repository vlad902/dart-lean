module

public import DartLean.Slop.Rings.R_17.Def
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

namespace DartLean

@[dart_ring_fact]
theorem R_17_jacobson_eq : Ring.jacobson R_17 = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_17_units_eq : units R_17 = Set.univ \ {0} := by
  ext x
  simp [units, isUnit_iff_ne_zero]

@[dart_ring_fact]
theorem R_17_zeroDivisors_eq : zeroDivisors R_17 = {0} := by
  ext x
  simp [zeroDivisors, mem_nonZeroDivisors_iff_ne_zero]

@[dart_ring_fact]
theorem R_17_idempotents_eq : idempotents R_17 = {0, 1} := by
  ext x
  simp [idempotents, IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_17_nilpotents_eq : nilpotents R_17 = {0} := by
  ext x
  simp [nilpotents, isNilpotent_iff_eq_zero]

/-- **`SUBSET_000010` for `RING_000017`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_17_maximalIdeal_eq : IsLocalRing.maximalIdeal R_17 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
