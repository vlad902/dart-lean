module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_118.Param
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-! # The subsets of `RING_000118`

DaRT derives all of these from properties: `R_118` is a simple domain that is not a division ring
(the variable `t` is a nonzero non-unit), so its Jacobson radical, nilpotents, zero divisors,
singular ideals and socles are `{0}`, and its idempotents are `{0, 1}`. -/

namespace DartLean

universe u

namespace R_118

variable (prm : Param.{u})

/-- **`t ≠ 0` in `R = K[t; α, δ]`** — the general `OrePoly.X_ne_zero`. -/
theorem X_ne_zero : X prm ≠ 0 := OrePoly.X_ne_zero prm.δ

/-- **`t` is not a unit of `R = K[t; α, δ]`** — the general `OrePoly.not_isUnit_X`. -/
theorem not_isUnit_X : ¬ IsUnit (X prm) := OrePoly.not_isUnit_X prm.δ prm.alpha_injective

end R_118

end DartLean
