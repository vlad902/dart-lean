module

public import DartLean.RingProperty
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace DartLean

@[dart_property]
def P_43 : SymmetricRingProperty where
  toPred R := Finite R
  well_defined φ _ := Finite.ofBijective φ.bijective
  symmetric _ := Finite.ofBijective MulOpposite.op_bijective

section

universe v w

private theorem P_43.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : Finite R) : Finite S := Finite.ofBijective φ.bijective

/-- `P_43` ("finite") is invariant under `ULift`. -/
theorem P_43.ulift_iff : RingPropertyULifts.{v, w} P_43 P_43 := fun {R : Type v} [Ring R] =>
  ⟨P_43.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_43.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
