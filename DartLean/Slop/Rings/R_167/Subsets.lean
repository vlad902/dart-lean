module

public import DartLean.Slop.Rings.R_167.Def
public import DartLean.Ring
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_167_units_eq : units R_167 = {1, -1} := by
  ext f
  change IsUnit (f : MvPolynomial ℕ ℤ) ↔ _
  rw [MvPolynomial.isUnit_iff_eq_C_of_isReduced]
  simp [Int.isUnit_iff]

end DartLean
