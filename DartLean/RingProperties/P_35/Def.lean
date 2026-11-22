module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_35 : SymmetricRingProperty where
  toPred R := ∀ a b : R, a * b = 0 → b * a = 0
  well_defined {R S} _ _ φ h a b hab := by
    refine φ.symm.map_eq_zero_iff.mp ?_
    rw [map_mul]
    exact  h _ _ (φ.injective (by simpa))
  symmetric {R} _ h a b hab := by
    have := h _ _ (by simpa using congrArg MulOpposite.unop hab)
    exact MulOpposite.unop_injective (by simpa)

section

universe v w

private theorem P_35.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b : R, a * b = 0 → b * a = 0) : ∀ a b : S, a * b = 0 → b * a = 0 := by
  intro a b hab
  refine φ.symm.map_eq_zero_iff.mp ?_
  rw [map_mul]
  exact h _ _ (φ.injective (by simpa))

/-- `P_35` ("reversible") is invariant under `ULift`. -/
theorem P_35.ulift_iff : RingPropertyULifts.{v, w} P_35 P_35 := fun {R : Type v} [Ring R] =>
  ⟨P_35.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_35.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
