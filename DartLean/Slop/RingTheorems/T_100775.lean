module

public import DartLean.Slop.FPF.DuoBezoutFPF
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100775` — Bezout (L) ∧ duo (R) ⟹ Bezout (R)

**Proof.**  Let `x₁, …, xₙ ∈ R` and `R x₁ + ⋯ + R xₙ = R d` (left Bezout).  Right duo means every
right ideal is two-sided, so `R y ⊆ y R` for every `y`.  Then each `xᵢ ∈ R d ⊆ d R`, so
`Σ xᵢ R ⊆ d R`; and `d ∈ Σ R xᵢ ⊆ Σ xᵢ R`.  Hence `Σ xᵢ R = d R`
(`DuoBezoutFPF.isBezout_op_of_rightDuo`).  No domain or other hypothesis is used.

Elementary; no source is known, so the citation list is empty. -/

variable {R : Type u} [Ring R]

/-- **T_100775** (`2:67 ∧ 3:84 ⟹ 3:67`): *left Bezout ∧ right duo ⟹ right Bezout.* -/
@[dart_ring_theorem]
theorem T_100775 : P_67.left R ∧ P_84.right R → P_67.right R := by
  rintro ⟨h67, h84⟩
  have : IsBezout R := h67
  exact DuoBezoutFPF.isBezout_op_of_rightDuo (DuoBezoutFPF.rightDuo_elem h84)

/-- Mirror of **T_100775** (`3:67 ∧ 2:84 ⟹ 2:67`): *right Bezout ∧ left duo ⟹ left Bezout.* -/
theorem T_100775_left : P_67.right R ∧ P_84.left R → P_67.left R := fun ⟨h67, h84⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_100775 (R := Rᵐᵒᵖ) ⟨h67, RingProperty.right_op_of_left R h84⟩)

end DartLean
