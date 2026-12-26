module

public import DartLean.Slop.Rings.R_101639.Properties

@[expose] public section

/-! # Faticoni 1987 Thm 5.1 (c′) ⟹ (a) is false, even with the note added in proof

T. G. Faticoni, *Semi-perfect FPF rings and applications*, J. Algebra **107** (1987) 297–315,
**Theorem 5.1**: "Let R be a semi-perfect ring. The following are equivalent. (a) R is right PF.
… (c′) R is right FPF and left Kasch."  The proof of (c′) ⟹ (a) (p. 312) is "follows as in
(c) ⟹ (a)", which uses right Kasch.

The **note added in proof** (p. 314) adds the hypothesis `𝒞_r(0) = 𝒞(0)` to 5.1–5.5: every right
regular element (`r(c) = 0`, i.e. left multiplication by `c` is injective; Faticoni (1.2)) is
regular (`RightRegularIsRegular`).

**Counterexample**: `R_101639 ⟨ℚ⟩ = A∞ᵐᵒᵖ` (`DartLean/Slop/Rings/R_101639/`) is local (hence
semiperfect), right self-injective, right FPF and left Kasch, its right regular elements are units,
and it is not right Kasch, hence not right PF.  So (c′) ⟹ (a) fails, with or without the note's
hypothesis.  The same ring shows that right FPF ∧ left Kasch does not imply right Kasch
(Faith–Page, *FPF Ring Theory*, Open Question 7, left-Kasch reading), already for local rings.

Conventions: `P.right R = P.toPred Rᵐᵒᵖ` (right modules are `Rᵐᵒᵖ`-modules), `P_25` semiperfect,
`P_79` FPF, `P_81` Kasch, `P_78` PF. -/

namespace DartLean

open R_101639

/-- Faticoni's `𝒞_r(0) = 𝒞(0)`: every right regular element (`r(c) = 0`) is also left regular. -/
def RightRegularIsRegular (R : Type) [Ring R] : Prop :=
  ∀ c : R, (∀ x, c * x = 0 → x = 0) → ∀ x, x * c = 0 → x = 0

/-- `R_101639` satisfies `𝒞_r(0) = 𝒞(0)`: right regular elements are units. -/
theorem rightRegularIsRegular_R_101639 (prm : R_101639.Param) :
    RightRegularIsRegular (R_101639 prm) := fun c hc x hx => by
  obtain ⟨u, rfl⟩ := R_101639.isUnit_of_mul_right_regular prm hc
  simpa using congrArg (· * ((u⁻¹ : (R_101639 prm)ˣ) : R_101639 prm)) hx

/-- **Faticoni 1987, Thm 5.1 (c′) ⟹ (a), is false even under the note added in proof**: a
semiperfect, right FPF, left Kasch ring with `𝒞_r(0) = 𝒞(0)` need not be right PF.
Witness: `R_101639 ⟨ℚ⟩`. -/
theorem not_faticoni1987_thm51_c'_imp_a :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R → P_81.left R → RightRegularIsRegular R →
      P_78.right R := fun h =>
  not_P_78_right_R_101639 ⟨ℚ⟩ (h _ (P_25_R_101639 ⟨ℚ⟩) (P_79_right_R_101639 ⟨ℚ⟩) (P_81_left_R_101639 ⟨ℚ⟩)
    (rightRegularIsRegular_R_101639 ⟨ℚ⟩))

/-- The statement without the note's hypothesis (Thm 5.1 (c′) ⟹ (a) as printed) is false too. -/
theorem not_faticoni1987_thm51_c'_imp_a_printed :
    ¬ ∀ (R : Type) [Ring R], P_25 R → P_79.right R → P_81.left R → P_78.right R := fun h =>
  not_faticoni1987_thm51_c'_imp_a fun R _ h25 h79 h81 _ => h R h25 h79 h81

/-- Right FPF ∧ left Kasch does not imply right Kasch, even for local, right self-injective rings
with `𝒞_r(0) = 𝒞(0)` (Faith–Page, *FPF Ring Theory*, Open Question 7, left-Kasch reading).
Witness: `R_101639 ⟨ℚ⟩`. -/
theorem not_local_P_80_right_P_79_right_P_81_left_imp_P_81_right :
    ¬ ∀ (R : Type) [Ring R], P_23 R → P_80.right R → P_79.right R → P_81.left R →
      RightRegularIsRegular R → P_81.right R := fun h =>
  not_P_81_right_R_101639 ⟨ℚ⟩ (h _ (P_23_R_101639 ⟨ℚ⟩) (P_80_right_R_101639 ⟨ℚ⟩) (P_79_right_R_101639 ⟨ℚ⟩)
    (P_81_left_R_101639 ⟨ℚ⟩) (rightRegularIsRegular_R_101639 ⟨ℚ⟩))

end DartLean
