module

public import DartLean.Slop.FPF.FPFSocleChainHelpers
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101019` — left FPF ∧ ACC on left annihilators ⟹ finitely generated left socle

No citation: this project's own proof; it is not stated in the FPF literature
(Faith–Page, *FPF Ring Theory*, LMS Lecture Note Series 88, 1984, and later FPF papers).

**Proof** (`FPFSocle.fg_socle_of_P_89_left`, in `DartLean/Slop/FPF/FPFSocleChainHelpers.lean`).
`FPFSocle.fg_socle`: a left FPF ring with no infinite independent family `(I j)` of nonzero
two-sided ideals has f.g. left socle. For such a family, `FPFSocle.exists_proj` gives for every
`E ⊆ ℕ` an element `b_E` acting on the right as the projection onto `⨁_{j ∈ E} I j`.
With `A_n = r(⋃_{j ≤ n} I j)`, the left annihilators `l(A_n)` then ascend strictly
(`I (n+1) ⊆ l(A_{n+1})`, while `b_{{n+1}} ∈ A_n` acts as the identity on `I (n+1)`),
contradicting ACC on left annihilators (`FPFSocle.not_P_89_left_of_indep`).
-/

variable {R : Type u} [Ring R]

/-- **T_101019** (side codes `2:79 ∧ 2:89 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_101019 : P_79.left R ∧ P_89.left R → P_99.left R :=
  fun ⟨h79, h⟩ => FPFSocle.fg_socle_of_P_89_left h79 h

/-- **T_101019, mirror** (side codes `3:79 ∧ 3:89 ⟹ 3:99`). -/
theorem T_101019_right : P_79.right R ∧ P_89.right R → P_99.right R :=
  fun ⟨h79, h⟩ => T_101019 (R := Rᵐᵒᵖ) ⟨h79, h⟩

end DartLean
