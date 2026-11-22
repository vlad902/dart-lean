module

public import DartLean.Slop.FPF.FPFRickartCSHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101015` — left Rickart ∧ left FPF ⟹ left CS

No citation: this project's own proof; searched Faith–Page, *FPF Ring Theory*
(LMS LN 88, 1984), Burgess, *On nonsingular right FPF rings* (Comm. Algebra 12, 1984) and
Ghashghaei–Koşan–Quynh, *A look at FPF rings* (J. Algebra Appl., 2025) without finding the
statement.

**Proof** (`FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left`).  Left Rickart ⟹ left nonsingular
(`T_61`) ⟹ semiprime (`T_609`, left FPF).  Let `Q = Qˡ_max(R)`, regular and left self-injective.
Each left ideal `N` is essential in `Qe ∩ R` for an idempotent `e` with `QN ⊆ Qe` essential.  By
Burgess 1984 Thm 1.3, `1 - e = c t⁻¹` with `c, t ∈ R` and `t` a unit of `Q`, so
`Qe ∩ R = {x | x (1 - e) = 0} = l_R(c)`, a summand by left Rickart.
-/

variable {R : Type u} [Ring R]

/-- **T_101015** (`2:72 ∧ 2:79 ⟹ 2:110`): *left Rickart ∧ left FPF ⟹ left CS*. -/
@[dart_ring_theorem]
theorem T_101015 : P_72.left R ∧ P_79.{u}.left R → P_110.left R := fun ⟨h72, h79⟩ =>
  P_110_of_isCSRing (FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left h72 h79)

/-- **T_101015, mirror** (`3:72 ∧ 3:79 ⟹ 3:110`): *right Rickart ∧ right FPF ⟹ right CS*. -/
theorem T_101015_right : P_72.right R ∧ P_79.{u}.right R → P_110.right R := fun ⟨h72, h79⟩ =>
  P_110_of_isCSRing (R := Rᵐᵒᵖ) (FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left h72 h79)

end DartLean
