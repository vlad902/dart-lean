module

public import DartLean.RingProperty

@[expose] public section

-- TODO PR?
@[to_additive]
lemma MulEquiv.isMulCommutative_iff {M N F : Type*} [Mul M] [Mul N] [EquivLike F M N] [MulEquivClass F M N] (f : F) :
    IsMulCommutative M ↔ IsMulCommutative N :=
  ⟨fun _ ↦ (f : M ≃* N).surjective.isMulCommutative, fun _ ↦ (f : M ≃* N).symm.surjective.isMulCommutative⟩

namespace DartLean

@[dart_property]
def P_1 : SymmetricRingProperty where
  toPred R := IsMulCommutative R
  well_defined φ h := MulEquiv.isMulCommutative_iff φ |>.mp h
  symmetric _ := inferInstance

section

universe v w

/-- `P_1` ("commutative") is invariant under `ULift`. -/
theorem P_1.ulift_iff : RingPropertyULifts.{v, w} P_1 P_1 := fun {R : Type v} [Ring R] =>
  MulEquiv.isMulCommutative_iff (ULift.ringEquiv : ULift.{w} R ≃+* R)

end

end DartLean
