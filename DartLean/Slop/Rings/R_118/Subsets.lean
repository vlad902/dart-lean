module

public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Rings.R_118.Param
public import DartLean.Slop.Rings.R_118.Def
public import DartLean.Ring
public import DartLean.Slop.OreExtension.OrePolyDegree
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

/-- **Units of `R = K[t; α, δ]`** are the nonzero constants. -/
theorem units_eq :
    {x : R_118.Gen prm | IsUnit x} = {x | ∃ a : prm.K, a ≠ 0 ∧ x = C prm a} := by
  ext x
  constructor
  · intro hx
    have h0 := OrePoly.natDegree_eq_zero_of_isUnit prm.δ prm.alpha_injective hx
    have hC := OrePoly.eq_C_of_natDegree_eq_zero prm.δ h0
    refine ⟨OrePoly.coeff prm.δ x 0, ?_, hC⟩
    intro h
    rw [h, map_zero] at hC
    exact hx.ne_zero hC
  · rintro ⟨a, ha, rfl⟩
    exact isUnit_C prm ha

end R_118

@[dart_ring_fact]
theorem R_118_units_eq :
    units R_118 =
      {x : R_118 | ∃ a : R_118.Param.cohnOp.K, a ≠ 0 ∧ x = R_118.C R_118.Param.cohnOp a} :=
  R_118.units_eq R_118.Param.cohnOp

end DartLean
