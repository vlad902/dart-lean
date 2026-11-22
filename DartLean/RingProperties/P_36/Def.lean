module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_36 : SymmetricRingProperty where
  toPred R := ∀ a b c : R, a * b * c = 0 → a * c * b = 0
  well_defined {R S} _ _ φ h := by
    intro a b c habc
    have h1 : φ.symm a * φ.symm b * φ.symm c = 0 := by
      rw [← map_mul, ← map_mul, habc, map_zero]
    have h2 := h _ _ _ h1
    have h3 : φ (φ.symm a * φ.symm c * φ.symm b) = 0 := by rw [h2, map_zero]
    rwa [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h3
  symmetric {R} _ h := by
    -- Cyclic invariance, obtained from the hypothesis at `(1, x, y * z)`.
    have hcyc : ∀ x y z : R, x * y * z = 0 → y * z * x = 0 := by
      intro x y z hxyz
      have := h 1 x (y * z) (by simpa [mul_assoc] using hxyz)
      simpa using this
    intro a b c habc
    have hu : c.unop * b.unop * a.unop = 0 := by
      have := congrArg MulOpposite.unop habc
      simpa [mul_assoc] using this
    have s1 := hcyc _ _ _ hu   -- b * a * c = 0
    have s2 := hcyc _ _ _ s1   -- a * c * b = 0
    have s3 := h _ _ _ s2      -- a * b * c = 0
    have s4 := hcyc _ _ _ s3   -- b * c * a = 0
    apply MulOpposite.unop_injective
    simpa [mul_assoc] using s4

section

universe v w

private theorem P_36.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ a b c : R, a * b * c = 0 → a * c * b = 0) :
    ∀ a b c : S, a * b * c = 0 → a * c * b = 0 := by
  intro a b c habc
  have h1 : φ.symm a * φ.symm b * φ.symm c = 0 := by
    rw [← map_mul, ← map_mul, habc, map_zero]
  have h2 := h _ _ _ h1
  have h3 : φ (φ.symm a * φ.symm c * φ.symm b) = 0 := by rw [h2, map_zero]
  rwa [map_mul, map_mul, φ.apply_symm_apply, φ.apply_symm_apply, φ.apply_symm_apply] at h3

/-- `P_36` is invariant under `ULift`. -/
theorem P_36.ulift_iff : RingPropertyULifts.{v, w} P_36 P_36 := fun {R : Type v} [Ring R] =>
  ⟨P_36.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_36.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
