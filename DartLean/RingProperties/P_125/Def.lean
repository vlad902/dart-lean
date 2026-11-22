module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Jacobson.Ring
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

@[dart_property]
def P_125 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsJacobsonRing R)
  (fun φ hjac ↦ (isJacobsonRing_iso φ).mp hjac) -- TODO: needs to be re-named upstream.

section

universe v w


theorem P_125.ulift_iff : RingPropertyULifts.{v, w} P_125 P_125 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hjac⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, (isJacobsonRing_iso ULift.ringEquiv).mp hjac⟩
  · rintro ⟨hcomm, hjac⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, (isJacobsonRing_iso ULift.ringEquiv.symm).mp hjac⟩

end

end DartLean
