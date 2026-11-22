module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Slop.Rings.R_27.Def

@[expose] public section

/-! # `R_27`: ring-property facts

Proofs of `P_m` facts about `R_27` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

instance R_27_isLocalRing : IsLocalRing R_27 :=
  inferInstanceAs (IsLocalRing (PowerSeries ℝ))

instance R_27_isDomain : IsDomain R_27 := inferInstanceAs (IsDomain (PowerSeries ℝ))

instance R_27_isDiscreteValuationRing : IsDiscreteValuationRing R_27 :=
  inferInstanceAs (IsDiscreteValuationRing (PowerSeries ℝ))

/-- `ℝ[[x]]` is `(x)`-adically complete, and `(x)` is its maximal ideal
(`PowerSeries.maximalIdeal_eq_span_X`). -/
instance R_27_isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal R_27) R_27 := by
  have hm : IsLocalRing.maximalIdeal R_27 = Ideal.span {(PowerSeries.X : PowerSeries ℝ)} :=
    PowerSeries.maximalIdeal_eq_span_X
  rw [hm]
  exact inferInstanceAs
    (IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℝ)}) (PowerSeries ℝ))

/-- **`PROP_000161` ("complete discrete valuation ring") for `RING_000027`, `ℝ[[x]]`.**  The
`IsAdicComplete` instance is the one established above; `ℝ[[x]]` is a DVR because `ℝ`
is a field. -/
@[dart_ring_property]
theorem P_161_R_27 : P_161 R_27 := P_161_of_isAdicComplete R_27

end

end DartLean
