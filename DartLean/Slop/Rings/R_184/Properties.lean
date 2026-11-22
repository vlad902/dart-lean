module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import Mathlib.RingTheory.AdicCompletion.Completeness
public import Mathlib.RingTheory.PowerSeries.Inverse
public import DartLean.Slop.Rings.R_184.Def

@[expose] public section

/-! # `R_184`: ring-property facts

Proofs of `P_m` facts about `R_184` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

instance R_184_isLocalRing : IsLocalRing R_184 :=
  inferInstanceAs (IsLocalRing (PowerSeries ℚ))

instance R_184_isDomain : IsDomain R_184 := inferInstanceAs (IsDomain (PowerSeries ℚ))

instance R_184_isDiscreteValuationRing : IsDiscreteValuationRing R_184 :=
  inferInstanceAs (IsDiscreteValuationRing (PowerSeries ℚ))

/-- `ℚ[[X]]` is `(X)`-adically complete, and `(X)` is its maximal ideal. -/
instance R_184_isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal R_184) R_184 := by
  have hm : IsLocalRing.maximalIdeal R_184 = Ideal.span {(PowerSeries.X : PowerSeries ℚ)} :=
    PowerSeries.maximalIdeal_eq_span_X
  rw [hm]
  exact inferInstanceAs
    (IsAdicComplete (Ideal.span {(PowerSeries.X : PowerSeries ℚ)}) (PowerSeries ℚ))

/-- **`PROP_000161` ("complete discrete valuation ring") for `RING_000184`, `ℚ[[X]]`.** -/
@[dart_ring_property]
theorem P_161_R_184 : P_161 R_184 := P_161_of_isAdicComplete R_184

end

end DartLean
