module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_32 : SymmetricRingProperty where
  toPred R := ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0
  well_defined {R S} _ _ φ h := by
    intro a' b' hab x'
    have hab' : φ.symm a' * φ.symm b' = 0 := by
      apply φ.injective
      simp [hab]
    have hx := h _ _ hab' (φ.symm x')
    have : φ (φ.symm a' * φ.symm x' * φ.symm b') = φ 0 := by rw [hx]
    simpa using this
  symmetric {R} _ h := by
    intro a b hab x
    have hab' : b.unop * a.unop = 0 := by
      have := congrArg MulOpposite.unop hab
      simpa using this
    have hx := h _ _ hab' x.unop
    apply MulOpposite.unop_injective
    simpa [mul_assoc] using hx

section

universe v w

private theorem P_32.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b : R, a * b = 0 → ∀ x : R, a * x * b = 0) :
    ∀ a b : S, a * b = 0 → ∀ x : S, a * x * b = 0 := by
  intro a' b' hab x'
  have hab' : φ.symm a' * φ.symm b' = 0 := by
    apply φ.injective
    simp [hab]
  have hx := h _ _ hab' (φ.symm x')
  have : φ (φ.symm a' * φ.symm x' * φ.symm b') = φ 0 := by rw [hx]
  simpa using this

/-- `P_32` is invariant under `ULift`. -/
theorem P_32.ulift_iff : RingPropertyULifts.{v, w} P_32 P_32 := fun {R : Type v} [Ring R] =>
  ⟨P_32.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_32.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
