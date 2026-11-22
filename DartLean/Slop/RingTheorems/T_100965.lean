module

public import DartLean.Slop.Distributive.SerialSemiprimeSIHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100965` — right chain ∧ semiprime ∧ right linearly compact ⟹ domain

**Proof** (this project's own).  `R` is local (`T_71`), and the right chain condition makes
`FibredChain.FibredChainData` with central idempotents `{0, 1}` and `supp a = [a ≠ 0]`
(`SerialSemiprimeSI.chainData`): comparability is the chain condition; primeness follows from
semiprimeness (`a R b = 0 ⟹ b R a = 0`, then compare `a` and `b`); coset compactness is linear
compactness of `R_R` restricted to cosets of principal right ideals.  If `R` is not a domain,
`x y = 0` with `x, y ≠ 0` yields a nonzero `t` with `t² = 0` (`x`, `y` or `y x`), and `t ∈ J`.
The core theorem `FibredChain.false_of_full` (Zorn on states `(w, z, a, s)` with `w x a = z s`,
coset compactness for limits, Step 4″ `s = p X + s b k` for successors, Nakayama at a minimal
state) rules this out.

`[Nontrivial R]` is needed (the zero ring satisfies the hypotheses but is not a domain); DaRT
assumes nontrivial rings. -/

/-- **T_100965**: a right chain, semiprime, right linearly compact ring is a domain. -/
@[dart_ring_theorem]
theorem T_100965 (R : Type u) [Ring R] [Nontrivial R] :
    P_76.right R ∧ P_11 R ∧ P_170.right R → P_8 R := fun ⟨h76, h11, h170⟩ =>
  SerialSemiprimeSI.isDomain_of_chain_semiprime_LC R h76 h11 h170

/-- Mirror of **T_100965**: a left chain, semiprime, left linearly compact ring is a domain. -/
theorem T_100965_mirror (R : Type u) [Ring R] [Nontrivial R] :
    P_76.left R ∧ P_11 R ∧ P_170.left R → P_8 R := by
  rintro ⟨h76, h11, h170⟩
  have := T_100965 Rᵐᵒᵖ ⟨RingProperty.right_op_of_left R h76,
    (SymmetricRingProperty.symmetric_iff' R P_11).mp h11, RingProperty.right_op_of_left R h170⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_8).mpr this

end DartLean
