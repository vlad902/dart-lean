module

public import DartLean.Slop.Rings.R_3.Def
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
theorem R_3_units_eq : units R_3 = {x : R_3 | x ≠ 0} := by
  dsimp [units, R_3]
  ext x
  exact isUnit_iff_ne_zero

/-- **`SUBSET_000010` for `RING_000003`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_3_maximalIdeal_eq : IsLocalRing.maximalIdeal R_3 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
