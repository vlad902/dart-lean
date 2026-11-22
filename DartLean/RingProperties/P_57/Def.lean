module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_57 : SymmetricRingProperty := .ofFieldProperty
  (fun R ↦ ∀ x : R, ∃ y : R, x = y * y)
  (fun φ hsq x ↦ by
    obtain ⟨y, hy⟩ := hsq (φ.symm x)
    refine ⟨φ y, by simpa using congrArg φ hy⟩)

section

universe v w

private theorem P57.transfer {R : Type*} {S : Type*} [Field R] [Field S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ y : R, x = y * y) : ∀ x : S, ∃ y : S, x = y * y := fun x => by
  obtain ⟨y, hy⟩ := h (φ.symm x)
  exact ⟨φ y, by simpa using congrArg φ hy⟩

/-- `P_57` (every element is a square) is invariant under `ULift`. -/
theorem P_57.ulift_iff : RingPropertyULifts.{v, w} P_57 P_57 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfR : IsField R := MulEquiv.isField hf ULift.ringEquiv.symm.toMulEquiv
    let := hfR.toField
    exact ⟨hfR, P57.transfer ULift.ringEquiv halg⟩
  · rintro ⟨hf, halg⟩
    let := hf.toField
    have hfU : IsField (ULift.{w} R) := MulEquiv.isField hf ULift.ringEquiv.toMulEquiv
    let := hfU.toField
    exact ⟨hfU, P57.transfer ULift.ringEquiv.symm halg⟩

end

end DartLean
