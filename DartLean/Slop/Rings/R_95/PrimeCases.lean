module

public import DartLean.Slop.Rings.R_95.Def
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! # `ℤ_(2) ↠ S_95`

`S_95` is the image of `ℤ_(2) = R_69` in `ℚ`, so every property of `R_69` that passes along
surjections (universal catenarity, universal Japaneseness, being a PID) passes to `S_95`. The
prime structure of `R_95 = R(ℚ, S_95)` is the generic `R_96.ker_le_of_isPrime`
(`DartLean/Slop/Rings/R_96/PrimeCases.lean`). -/

/-- `ℤ_(2) ↠ S_95`. -/
noncomputable def R69toS95 : R_69 →+* S_95 := R_69toRat.rangeRestrict

theorem R69toS95_surjective : Function.Surjective R69toS95 :=
  R_69toRat.rangeRestrict_surjective

/-- `S_95 ≅ ℤ_(2)` is a PID. -/
instance isPrincipalIdealRing_S_95 : IsPrincipalIdealRing S_95 :=
  IsPrincipalIdealRing.of_surjective R69toS95 R69toS95_surjective

end DartLean
