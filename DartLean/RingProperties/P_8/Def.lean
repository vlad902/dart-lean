module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_8 : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h
  symmetric _ := inferInstance

section

universe v w

/-- `P_8` is invariant under `ULift`, so facts about `Type`-rings transfer to every universe. -/
theorem P_8.ulift_iff : RingPropertyULifts.{v, w} P_8 P_8 := fun {R : Type v} [Ring R] =>
  ⟨fun h => (ULift.ringEquiv : ULift.{w} R ≃+* R).isDomain_iff.mp h,
   fun h => (ULift.ringEquiv : ULift.{w} R ≃+* R).isDomain_iff.mpr h⟩

end

end DartLean
