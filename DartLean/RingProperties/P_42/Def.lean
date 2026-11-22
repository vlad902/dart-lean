module

public import DartLean.RingProperty
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Basic

@[expose] public section

namespace DartLean

@[dart_property]
def P_42 : SymmetricRingProperty where
  toPred R := IsStablyFiniteRing R
  well_defined φ h := (RingEquiv.isStablyFiniteRing_iff φ).mp h
  symmetric _ := inferInstance

section

universe v w

private theorem P_42.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsStablyFiniteRing R) : IsStablyFiniteRing S :=
  (RingEquiv.isStablyFiniteRing_iff φ).mp h

/-- `P_42` is invariant under `ULift`. -/
theorem P_42.ulift_iff : RingPropertyULifts.{v, w} P_42 P_42 := fun {R : Type v} [Ring R] =>
  ⟨P_42.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_42.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
