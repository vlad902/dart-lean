module

public import DartLean.Slop.Endomorphism.EndFiniteRankQuotDeriv
public import DartLean.Slop.Rings.R_28.Def
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

universe u

/-! # The member WQ: `k = End_{ℚ(t)}(ℚ(t)^(ℕ)) / (finite rank)` with `[D, ·]`

`RING_000058` over `ℚ(t)` instead of `ℚ`: simple, characteristic `0`, `k ≅ k²` as left modules.
`D` is `d/dt` on the coordinates of `ℚ(t)^(ℕ)`; `[D, ·]` preserves the finite-rank ideal and is
non-inner because it sends the central scalar `t` to `1` (`EFRQ.not_isInner_derivQ`). -/

/-- **WQ** `= (End_{ℚ(t)}(ℚ(t)^(ℕ))/S, [D, ·])`. -/
noncomputable def R_28.paramWQ : R_28.Param.{u} where
  k := EFRQ.Q R_28.Wit.{u}
  algebra := R_28.ratAlgebra ((EFRQ.scal (K := R_28.Wit.{u})).comp (algebraMap ℚ R_28.Wit.{u}))
  d := EFRQ.derivQ R_28.witDeriv.{u}
  not_inner := EFRQ.not_isInner_derivQ R_28.witDeriv.{u} (c := ULift.up RatFunc.X)
    (by rw [R_28.witDeriv_X]; exact one_ne_zero)
  dSimple := R_28.dSimple_of_isSimpleRing _

end DartLean
