module

public import DartLean.RingProperty
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin

@[expose] public section

namespace DartLean

@[dart_property]
def P_4 : SymmetricRingProperty where
  toPred R := IsSimpleRing R ∧ IsArtinianRing R
  well_defined φ h := by
    obtain ⟨h1, h2⟩ := h
    exact ⟨IsSimpleRing.of_ringEquiv φ h1, RingEquiv.isArtinianRing φ⟩
  symmetric h := by
    obtain ⟨h₁, h₂⟩ := h
    have : IsSemisimpleRing _ := IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr h₂
    exact ⟨inferInstance, IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mp inferInstance⟩

section

universe v w

private theorem P_4.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsSimpleRing R ∧ IsArtinianRing R) : IsSimpleRing S ∧ IsArtinianRing S := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨IsSimpleRing.of_ringEquiv φ h1, RingEquiv.isArtinianRing φ⟩

/-- `P_4` ("simple Artinian ring") is invariant under `ULift`. -/
theorem P_4.ulift_iff : RingPropertyULifts.{v, w} P_4 P_4 := fun {R : Type v} [Ring R] =>
  ⟨P_4.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_4.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
