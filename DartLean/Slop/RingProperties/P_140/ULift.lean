module

public import DartLean.RingProperties.P_140.Def

@[expose] public section

universe v w

namespace DartLean

/-- `P_140` (`P_139 ∧ P_64.left`) is invariant under `ULift`. -/
theorem P_140.ulift_iff : RingPropertyULifts.{v, w} P_140 P_140 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, h₁, h₂⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, P_139.ulift_iff.mp h₁, P_64.ulift_iff.mp h₂⟩
  · rintro ⟨hcomm, h₁, h₂⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, P_139.ulift_iff.mpr h₁, P_64.ulift_iff.mpr h₂⟩

end DartLean
