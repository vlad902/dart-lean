module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

namespace DartLean

@[dart_property]
def P_64 : RingProperty where
  toPred R := IsNoetherianRing R
  well_defined φ _ := isNoetherianRing_of_ringEquiv _ φ

section

universe v w

/-- `P_64` (Noetherian) is invariant under `ULift`. -/
theorem P_64.ulift_iff : RingPropertyULifts.{v, w} P_64 P_64 := fun {R : Type v} [Ring R] =>
  ⟨fun h => @isNoetherianRing_of_ringEquiv _ _ _ _ ULift.ringEquiv h,
    fun h => @isNoetherianRing_of_ringEquiv _ _ _ _ ULift.ringEquiv.symm h⟩

end

end DartLean
