module

public import DartLean.RingProperty
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

namespace DartLean

@[dart_property]
def P_5 : SymmetricRingProperty where
  toPred R := IsSemisimpleRing R
  well_defined φ _ := RingEquiv.isSemisimpleRing φ
  symmetric _ := inferInstance

section

universe v w

private theorem P_5.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSemisimpleRing R) : IsSemisimpleRing S := RingEquiv.isSemisimpleRing φ

/-- `P_5` ("semisimple ring") is invariant under `ULift`. -/
theorem P_5.ulift_iff : RingPropertyULifts.{v, w} P_5 P_5 := fun {R : Type v} [Ring R] =>
  ⟨P_5.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_5.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
