module

public import DartLean.Slop.OreExtension.WeylAlgebraField
public import DartLean.Slop.Rings.R_28.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

universe u

/-! # The member WA: `k = A₁(ℚ(t))` with `d/dt` on the coefficients

`k = ℚ(t)[q][p; ∂_q]` (`WeylK.A1`), simple of characteristic `0` (`WeylK.isSimpleRing`), and
`d = WeylK.weylD (d/dt)` (`d/dt` on the coefficients of `ℚ(t)[q]`, `p ↦ 0`), non-inner because
it moves the central element `t`. -/

/-- **WA** `= (A₁(ℚ(t)), d/dt)`. -/
noncomputable def R_28.paramWA : R_28.Param.{u} where
  k := WeylK.A1 R_28.Wit.{u}
  algebra := R_28.ratAlgebra (((DiffPoly.C (WeylK.dq R_28.Wit.{u})).comp _root_.Polynomial.C).comp
    (algebraMap ℚ R_28.Wit.{u}))
  d := WeylK.weylD R_28.witDeriv.{u}
  not_inner := WeylK.not_isInner_weylD _ (c := ULift.up RatFunc.X)
    (by rw [R_28.witDeriv_X]; exact one_ne_zero)
  dSimple := @R_28.dSimple_of_isSimpleRing _ _ (WeylK.isSimpleRing _) _

/-- The coefficient ring `A₁(ℚ(t))` of WA is simple. -/
instance R_28.isSimpleRing_paramWA_k : IsSimpleRing R_28.paramWA.{u}.k := WeylK.isSimpleRing _

/-- **WA is involutive** (`PROP_000163`): `q ↦ q`, `p ↦ −p`, `x ↦ −x`. -/
theorem P_163_R_28_paramWA : P_163 (R_28 R_28.paramWA.{u}) :=
  show P_163 (DiffPoly R_28.paramWA.{u}.d) from WeylK.P_163_weylD R_28.witDeriv.{u}

end DartLean
