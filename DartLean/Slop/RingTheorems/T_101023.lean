module

public import DartLean.Slop.FPF.FPFRickartCSHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101023` — left Rickart ∧ left FPF ⟹ right CS

No citation: this project's own proof; not stated in Faith–Page (1984), Burgess (1984), Page,
*FPF rings and some conjectures of C. Faith* (Canad. Math. Bull. 26, 1983) or
Ghashghaei–Koşan–Quynh (2025).

**Proof** (`FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left`).  `R` is semiprime and left
nonsingular as in `T_101015`, and Baer (`T_101015` + `T_620`).  Let `K` be a right ideal; the
summand `gR = r(l(K))` contains `K`.  If `0 ≠ y ∈ gR` with `yR ∩ K = 0`, then in `Q = Qˡ_max(R)`
the right ideals `KQ` and `yQ` meet in `0` (clear denominators with Burgess's unit right
denominators).  `Q` is right self-injective (Faith–Page 3.5 + the regular self-injective FPF
structure theory), so right Ikeda–Nakayama gives `h ∈ Q` with `hK = 0`, `hy = y`.  A dense left
ideal brings `h` into `R`: some `x = dh ∈ R` has `xK = 0` and `xy = dy ≠ 0`, contradicting
`y ∈ r(l(K))`.  This avoids identifying `Qˡ_max` with `Qʳ_max`.
-/

variable {R : Type u} [Ring R]

/-- **T_101023** (`2:72 ∧ 2:79 ⟹ 3:110`): *left Rickart ∧ left FPF ⟹ right CS*. -/
@[dart_ring_theorem]
theorem T_101023 : P_72.left R ∧ P_79.{u}.left R → P_110.right R := fun ⟨h72, h79⟩ =>
  P_110_of_isCSRing (R := Rᵐᵒᵖ) (FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left h72 h79)

/-- **T_101023, mirror** (`3:72 ∧ 3:79 ⟹ 2:110`): *right Rickart ∧ right FPF ⟹ left CS*. -/
theorem T_101023_right : P_72.right R ∧ P_79.{u}.right R → P_110.left R := fun ⟨h72, h79⟩ =>
  (RingProperty.left_iff_right_op R).2 (P_110_of_isCSRing (R := Rᵐᵒᵖᵐᵒᵖ)
    (FPFRickartCS.isCSRing_op_of_P_72_left_of_P_79_left (B := Rᵐᵒᵖ) h72 h79))

end DartLean
