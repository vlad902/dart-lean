module

public import DartLean.Slop.CommutativeAlgebra.CompleteLocalDVR
public import DartLean.Slop.Rings.R_84.Def

@[expose] public section

/-! # `R_84`: ring-property facts

Proofs of `P_m` facts about `R_84` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

instance R_84_isLocalRing : IsLocalRing R_84 := inferInstanceAs (IsLocalRing (PadicInt 2))

instance R_84_isDomain : IsDomain R_84 := inferInstanceAs (IsDomain (PadicInt 2))

instance R_84_isDiscreteValuationRing : IsDiscreteValuationRing R_84 :=
  inferInstanceAs (IsDiscreteValuationRing (PadicInt 2))

/-- Mathlib's own `IsAdicComplete (maximalIdeal ℤ_[p]) ℤ_[p]`, transported to `R_84`. -/
instance R_84_isAdicComplete : IsAdicComplete (IsLocalRing.maximalIdeal R_84) R_84 :=
  inferInstanceAs (IsAdicComplete (IsLocalRing.maximalIdeal (PadicInt 2)) (PadicInt 2))

/-- **`PROP_000143` ("complete local") for `RING_000084`, the `2`-adic integers `ℤ₂`.**  DART's
reason: "it is the completion of `ℤ` at `p`". -/
@[dart_ring_property]
theorem P_143_R_84 : P_143 R_84 := P_143_of_isAdicComplete R_84

end

section

/-- **`PROP_000161` ("complete discrete valuation ring") for `RING_000084`, `ℤ₂`.** -/
@[dart_ring_property]
theorem P_161_R_84 : P_161 R_84 := P_161_of_isAdicComplete R_84

end

end DartLean
