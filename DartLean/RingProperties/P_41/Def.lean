module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_41 : SymmetricRingProperty where
  toPred R := IsDedekindFiniteMonoid R
  well_defined φ h := (MulEquivClass.isDedekindFiniteMonoid_iff φ).mp h
  symmetric _ := inferInstance

section

universe v w

private theorem P_41.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsDedekindFiniteMonoid R) : IsDedekindFiniteMonoid S :=
  (MulEquivClass.isDedekindFiniteMonoid_iff φ).mp h

/-- `P_41` is invariant under `ULift`. -/
theorem P_41.ulift_iff : RingPropertyULifts.{v, w} P_41 P_41 := fun {R : Type v} [Ring R] =>
  ⟨P_41.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_41.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
