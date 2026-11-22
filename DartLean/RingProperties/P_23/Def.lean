module

public import DartLean.RingProperty
public import Mathlib.Algebra.Group.Units.Opposite
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

@[expose] public section

namespace DartLean

@[dart_property]
def P_23 : SymmetricRingProperty where
  toPred R := IsLocalRing R
  well_defined φ _ := φ.isLocalRing
  symmetric _ := inferInstance

section

universe v w

private theorem P_23.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsLocalRing R) : IsLocalRing S := φ.isLocalRing

/-- `P_23` ("local ring") is invariant under `ULift`. -/
theorem P_23.ulift_iff : RingPropertyULifts.{v, w} P_23 P_23 := fun {R : Type v} [Ring R] =>
  ⟨P_23.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_23.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
