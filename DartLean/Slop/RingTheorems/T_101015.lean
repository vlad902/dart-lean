module

public import DartLean.Slop.FPF.FPFRickartCSHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101015` — left Rickart ∧ left FPF ⟹ left and right CS

*Ring is Rickart on the left AND ring is finitely pseudo-Frobenius on the left ===> ring is CS on
the left and right.*

No citation: this project's own proof; searched Faith–Page, *FPF Ring Theory*
(LMS LN 88, 1984), Burgess, *On nonsingular right FPF rings* (Comm. Algebra 12, 1984),
Page, *FPF rings and some conjectures of C. Faith* (Canad. Math. Bull. 26, 1983) and
Ghashghaei–Koşan–Quynh, *A look at FPF rings* (J. Algebra Appl., 2025) without finding either
half.

**Proof, left CS** (`FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left`).  Left Rickart ⟹ left
nonsingular (`T_61`) ⟹ semiprime (`T_609`, left FPF).  Let `Q = Qˡ_max(R)`, regular and left
self-injective.  Each left ideal `N` is essential in `Qe ∩ R` for an idempotent `e` with `QN ⊆ Qe`
essential.  By Burgess 1984 Thm 1.3, `1 - e = c t⁻¹` with `c, t ∈ R` and `t` a unit of `Q`, so
`Qe ∩ R = {x | x (1 - e) = 0} = l_R(c)`, a summand by left Rickart.

**Proof, right CS** (`FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left`).  `R` is semiprime and
left nonsingular as above, and Baer (left CS + `T_620`).  Let `K` be a right ideal; the summand
`gR = r(l(K))` contains `K`.  If `0 ≠ y ∈ gR` with `yR ∩ K = 0`, then in `Q` the right ideals `KQ`
and `yQ` meet in `0` (clear denominators with Burgess's unit right denominators).  `Q` is right
self-injective (Faith–Page 3.5 + the regular self-injective FPF structure theory), so right
Ikeda–Nakayama gives `h ∈ Q` with `hK = 0`, `hy = y`.  A dense left ideal brings `h` into `R`:
some `x = dh ∈ R` has `xK = 0` and `xy = dy ≠ 0`, contradicting `y ∈ r(l(K))`.  This avoids
identifying `Qˡ_max` with `Qʳ_max`.
-/

variable {R : Type u} [Ring R]

/-- **T_101015** (`2:72 ∧ 2:79 ⟹ 1:110`): *left Rickart ∧ left FPF ⟹ left and right CS*. -/
@[dart_ring_theorem]
theorem T_101015 : P_72.left R ∧ P_79.{u}.left R → P_110.left R ∧ P_110.right R :=
  fun ⟨h72, h79⟩ =>
    ⟨P_110_of_isCSRing (FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left h72 h79),
      P_110_of_isCSRing (R := Rᵐᵒᵖ) (FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left h72 h79)⟩

/-- **T_101015, mirror** (`3:72 ∧ 3:79 ⟹ 1:110`): *right Rickart ∧ right FPF ⟹ left and right
CS*. -/
theorem T_101015_right : P_72.right R ∧ P_79.{u}.right R → P_110.left R ∧ P_110.right R :=
  fun ⟨h72, h79⟩ =>
    ⟨(RingProperty.left_iff_right_op R).2 (P_110_of_isCSRing (R := Rᵐᵒᵖᵐᵒᵖ)
      (FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left (B := Rᵐᵒᵖ) h72 h79)),
      P_110_of_isCSRing (R := Rᵐᵒᵖ) (FPFRickartCS.isCSRing_of_P_72_left_of_P_79_left h72 h79)⟩

end DartLean
