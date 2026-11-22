module

public import DartLean.RingProperty
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

@[expose] public section

namespace DartLean

@[dart_property]
def P_160 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ ∃ _ : IsDomain R, IsDiscreteValuationRing R)
  (fun φ h ↦ by
    obtain ⟨hdom, hdvr⟩ := h
    have hdomS := φ.isDomain_iff.mp hdom
    exact ⟨hdomS, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ⟩)

section

universe v w

/-- Heterogeneous transfer of `P_160`'s predicate (discrete valuation ring) along a ring
isomorphism of commutative rings. -/
theorem P160.of_ringEquiv {R S : Type*} [CommRing R] [CommRing S] (φ : R ≃+* S)
    (h : ∃ _ : IsDomain R, IsDiscreteValuationRing R) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S := by
  obtain ⟨hdom, hdvr⟩ := h
  have hdomS := φ.isDomain_iff.mp hdom
  exact ⟨hdomS, IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing φ⟩

/-- `P_160` is invariant under `ULift`. -/
theorem P_160.ulift_iff : RingPropertyULifts.{v, w} P_160 P_160 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P160.of_ringEquiv ULift.ringEquiv hp⟩
  · rintro ⟨hc, hp⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P160.of_ringEquiv ULift.ringEquiv.symm hp⟩

end

end DartLean
