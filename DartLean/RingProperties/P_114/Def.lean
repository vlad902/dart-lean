module

public import DartLean.RingProperty
public import DartLean.RingProperties.P_111.Def -- `isMulCommutative_ulift_iff`

@[expose] public section

namespace DartLean

@[dart_property]
def P_114 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ IsDomain R ∧ UniqueFactorizationMonoid R)
  (fun φ ⟨hdom, hufm⟩ ↦ ⟨φ.isDomain_iff.mp hdom, φ.toMulEquiv.uniqueFactorizationMonoid hufm⟩)

section

universe v w


theorem P_114.ulift_iff : RingPropertyULifts.{v, w} P_114 P_114 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, hdom, hufm⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ULift.ringEquiv.isDomain_iff.mp hdom,
      ULift.ringEquiv.toMulEquiv.uniqueFactorizationMonoid hufm⟩
  · rintro ⟨hcomm, hdom, hufm⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ULift.ringEquiv.symm.isDomain_iff.mp hdom,
      ULift.ringEquiv.symm.toMulEquiv.uniqueFactorizationMonoid hufm⟩

end

end DartLean
