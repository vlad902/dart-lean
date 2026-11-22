module

public import DartLean.RingProperty
public import Mathlib.RingTheory.SimpleRing.Congr

@[expose] public section

namespace DartLean

@[dart_property]
def P_3 : SymmetricRingProperty where
  toPred R := IsSimpleRing R
  well_defined φ h := IsSimpleRing.of_ringEquiv φ h
  symmetric _ := inferInstance

section

universe v w

/-- `P_3` ("simple ring") is invariant under `ULift`. -/
theorem P_3.ulift_iff : RingPropertyULifts.{v, w} P_3 P_3 := fun {R : Type v} [Ring R] =>
  ⟨fun h => IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{w} R ≃+* R) h,
   fun h => IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{w} R ≃+* R).symm h⟩

end

end DartLean
