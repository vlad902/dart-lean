module

public import DartLean.Slop.FPF.FPFSocleChainHelpers
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101022` — left FPF ∧ ACC on principal right ideals ⟹ finitely generated left socle

No citation: this project's own proof; it is not stated in the FPF literature
(Faith–Page, *FPF Ring Theory*, LMS Lecture Note Series 88, 1984, and later FPF papers).

**Proof** (`FPFSocle.fg_socle_of_P_88_right`, in `DartLean/Slop/FPF/FPFSocleChainHelpers.lean`).
`FPFSocle.fg_socle`: a left FPF ring with no infinite independent family `(I j)` of nonzero
two-sided ideals has f.g. left socle. For such a family, `FPFSocle.exists_proj` gives for every
`E ⊆ ℕ` an element `b_E` acting on the right as the projection onto `⨁_{j ∈ E} I j`.
Pick `0 ≠ x j ∈ I j` and put `y n = x 0 + ⋯ + x n`. Then `y n = y (n+1) b_{[0,n]}`, so
`y n R ⊆ y (n+1) R`; and `y (n+1) = y n r` would put `x (n+1) = y n r - y n` in
`(I 0 + ⋯ + I n) ∩ I (n+1) = 0`. So the principal right ideals `y n R` ascend strictly,
contradicting ACC on principal right ideals (`FPFSocle.not_P_88_right_of_indep`).
-/

variable {R : Type u} [Ring R]

/-- **T_101022** (side codes `2:79 ∧ 3:88 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_101022 : P_79.left R ∧ P_88.right R → P_99.left R :=
  fun ⟨h79, h⟩ => FPFSocle.fg_socle_of_P_88_right h79 h

/-- **T_101022, mirror** (side codes `3:79 ∧ 2:88 ⟹ 3:99`). -/
theorem T_101022_right : P_79.right R ∧ P_88.left R → P_99.right R :=
  fun ⟨h79, h⟩ => T_101022 (R := Rᵐᵒᵖ) ⟨h79, RingProperty.right_op_of_left R h⟩

end DartLean
