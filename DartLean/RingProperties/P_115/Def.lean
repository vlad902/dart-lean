module

public import DartLean.RingProperty
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

@[dart_property]
def P_115 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsRegularLocalRing R)
  (fun {R S} _ _ φ hreg ↦ by
    have := φ.isLocalRing
    have := isNoetherianRing_of_ringEquiv R φ
    constructor
    rw [← IsLocalRing.map_ringEquiv_maximalIdeal φ,
      Ideal.spanFinrank_map_eq_of_ringEquiv φ, hreg.spanFinrank_maximalIdeal,
      RingEquiv.ringKrullDim φ])

section

universe v w

theorem P_115.ulift_iff : RingPropertyULifts.{v, w} P_115 P_115 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, (have := hpred; IsRegularLocalRing.of_ringEquiv ULift.ringEquiv)⟩
  · rintro ⟨hcomm, hpred⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, (have := hpred; IsRegularLocalRing.of_ringEquiv ULift.ringEquiv.symm)⟩

end

end DartLean
