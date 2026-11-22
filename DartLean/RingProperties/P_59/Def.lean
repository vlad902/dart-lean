module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_59 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∀ x y : R, ∃ z : R, x * x + y * y = z * z)
  (fun φ h x y ↦ by
    obtain ⟨z, hz⟩ := h (φ.symm x) (φ.symm y)
    refine ⟨φ z, by simpa using congrArg φ hz⟩)

section

universe v w

private theorem P59.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∀ x y : R, ∃ z : R, x * x + y * y = z * z) :
    ∀ x y : S, ∃ z : S, x * x + y * y = z * z := fun x y => by
  obtain ⟨z, hz⟩ := h (φ.symm x) (φ.symm y)
  exact ⟨φ z, by simpa using congrArg φ hz⟩

/-- `P_59` (sum of two squares is a square) is invariant under `ULift`. -/
theorem P_59.ulift_iff : RingPropertyULifts.{v, w} P_59 P_59 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P59.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P59.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
