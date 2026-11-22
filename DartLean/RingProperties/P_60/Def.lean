module

public import DartLean.RingProperty
public import Mathlib.Algebra.Ring.CharZero

@[expose] public section

namespace DartLean

@[dart_property]
def P_60 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ CharZero R)
  (fun φ h ↦ (φ.toRingHom.charZero_iff φ.injective).mp h)

section

universe v w

/-- `P_60` (characteristic zero) is invariant under `ULift`. -/
theorem P_60.ulift_iff : RingPropertyULifts.{v, w} P_60 P_60 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    have hinj : Function.Injective (ULift.ringEquiv.toRingHom : ULift.{w} R →+* R) :=
      ULift.ringEquiv.injective
    exact ⟨hfR, (RingHom.charZero_iff hinj).mp halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    have hinj : Function.Injective (ULift.ringEquiv.symm.toRingHom : R →+* ULift.{w} R) :=
      ULift.ringEquiv.symm.injective
    exact ⟨hfU, (RingHom.charZero_iff hinj).mp halg⟩

end

end DartLean
