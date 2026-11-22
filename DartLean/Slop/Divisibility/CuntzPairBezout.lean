module

public import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Bezout rings from Cuntz pairs

`span_pair_isPrincipal_of_cuntz`: a Cuntz pair `t₁s₁ = t₂s₂ = 1`, `t₁s₂ = t₂s₁ = 0` makes every
two-generated left ideal principal. `isBezout_of_cuntz` concludes that such a ring is left
Bezout (`P_67.left`).
-/

@[expose] public section

namespace DartLean

/-- **Bezout from a Cuntz pair.**  If `t₁s₁ = 1`, `t₁s₂ = 0`, `t₂s₁ = 0`, `t₂s₂ = 1` in a ring `R`,
then `R a + R b = R (s₁ a + s₂ b)`, so every two-generated left ideal is principal. -/
theorem span_pair_isPrincipal_of_cuntz {R : Type*} [Ring R] (s₁ s₂ t₁ t₂ : R)
    (h11 : t₁ * s₁ = 1) (h12 : t₁ * s₂ = 0) (h21 : t₂ * s₁ = 0) (h22 : t₂ * s₂ = 1) (a b : R) :
    (Ideal.span {a, b} : Ideal R).IsPrincipal := by
  refine ⟨⟨s₁ * a + s₂ * b, ?_⟩⟩
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro x (rfl | rfl)
    · refine Submodule.mem_span_singleton.2 ⟨t₁, ?_⟩
      rw [smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc, h11, h12, one_mul, zero_mul, add_zero]
    · refine Submodule.mem_span_singleton.2 ⟨t₂, ?_⟩
      rw [smul_eq_mul, mul_add, ← mul_assoc, ← mul_assoc, h21, h22, one_mul, zero_mul, zero_add]
  · rw [Submodule.span_le]
    rintro x rfl
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- A ring with a Cuntz pair is left Bezout (`P_67.left`). -/
theorem isBezout_of_cuntz {R : Type*} [Ring R] (s₁ s₂ t₁ t₂ : R)
    (h11 : t₁ * s₁ = 1) (h12 : t₁ * s₂ = 0) (h21 : t₂ * s₁ = 0) (h22 : t₂ * s₂ = 1) :
    IsBezout R := by
  constructor
  apply Submodule.fg_induction
  · exact fun _ => ⟨⟨_, rfl⟩⟩
  · rintro _ _ _ _ ⟨⟨x, rfl⟩⟩ ⟨⟨y, rfl⟩⟩
    rw [← Submodule.span_insert]
    exact span_pair_isPrincipal_of_cuntz s₁ s₂ t₁ t₂ h11 h12 h21 h22 x y

end DartLean
