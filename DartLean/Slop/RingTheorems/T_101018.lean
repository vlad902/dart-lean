module

public import DartLean.Slop.FPF.FPFSocleChainHelpers
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101018` — left FPF ∧ ACC on left or right annihilators ⟹ finitely generated left socle

No published source is known; the proof is this project's own.

**Proof** (`FPFSocle.fg_socle_of_P_89_right`, in `DartLean/Slop/FPF/FPFSocleChainHelpers.lean`).
`FPFSocle.fg_socle`: a left FPF ring with no infinite independent family `(I j)` of nonzero
two-sided ideals has f.g. left socle. For such a family, `FPFSocle.exists_proj` gives for every
`E ⊆ ℕ` an element `b_E` acting on the right as the projection onto `⨁_{j ∈ E} I j`.
The right annihilators `r(⋃_{j ≥ n} I j)` then ascend strictly (`b_{{n}}` lies in the
`(n+1)`-st but not the `n`-th), contradicting ACC on right annihilators
(`FPFSocle.not_P_89_right_of_indep`).
For ACC on left annihilators (`FPFSocle.fg_socle_of_P_89_left`), put
`A_n = r(⋃_{j ≤ n} I j)`; the left annihilators `l(A_n)` then ascend strictly
(`I (n+1) ⊆ l(A_{n+1})`, while `b_{{n+1}} ∈ A_n` acts as the identity on `I (n+1)`),
contradicting ACC on left annihilators (`FPFSocle.not_P_89_left_of_indep`).
-/

variable {R : Type u} [Ring R]

/-- **T_101018** (side codes `2:79 ∧ 4:89 ⟹ 2:99`): left FPF and ACC on left or right
annihilators imply finitely generated left socle. -/
@[dart_ring_theorem]
theorem T_101018 : P_79.left R ∧ (P_89.left R ∨ P_89.right R) → P_99.left R :=
  fun ⟨h79, h⟩ => h.elim (FPFSocle.fg_socle_of_P_89_left h79) (FPFSocle.fg_socle_of_P_89_right h79)

end DartLean
