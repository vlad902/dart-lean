module

public import DartLean.Slop.Valuation.ValuationPowerSeriesNotNormal
public import DartLean.Slop.RingTheorems.T_326
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.RingMetaProperty
public import DartLean.Slop.RingTheorems.T_307
public import DartLean.Slop.RingTheorems.T_319
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

/-! # Hand-written refutations for `P_118` -/

namespace DartLean

/-- **Power series rings — REFUTED.**  DART-unrecorded.  `R_100099.V` (a rank-`ω` valuation
domain) is a normal domain, hence normal (`T_326`), but `V⟦X⟧` is a domain that is not integrally
closed (Ohm, Trans. Amer. Math. Soc. 122 (1966), Thm. 0.1), so not normal (`T_326` again); see
`DartLean/Slop/Valuation/ValuationPowerSeriesNotNormal.lean`. -/
@[dart_metaproperty]
theorem not_MP_14_P_118.{u} : ¬ MP_14.{u} P_118 := fun h =>
  ValuationPowerSeriesNotNormal.not_P_127_powerSeries_colexHahnV.{u}
    (T_326.mpr ⟨show IsDomain (PowerSeries R_100099.V.{u}) from inferInstance,
      h (T_326.mp (T_319 (T_307 ValuationPowerSeriesNotNormal.P_123_colexHahnV.{u}))).2⟩)

end DartLean
