module

public import DartLean.Slop.Rings.R_85.Def
public import DartLean.Ring
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.Tactic.LinearCombination
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_85_units_eq : units R_85 = {x : R_85 | x ≠ 0} := by
  dsimp [units, R_85]
  ext x
  exact isUnit_iff_ne_zero

/-- **`SUBSET_000010` for `RING_000085`**: a field's unique maximal ideal is `0` (`T_100031`, with
`Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_85_maximalIdeal_eq : IsLocalRing.maximalIdeal R_85 = ⊥ :=
  IsLocalRing.maximalIdeal_eq_bot

end DartLean
