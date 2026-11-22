module

public import DartLean.Slop.RingTheorems.T_100967.DistribSIRegularHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100967` — right distributive ∧ semiprime ∧ left self-injective ⟹ von Neumann regular

It settles Jain's question (Fisher 1977, Problem 10: is a semiprime self-injective ring regular?)
for one-sided distributive rings.

**Proof** (this project's own).  Idempotents are central (right distributive), Stephenson's
criterion gives `x` with `a x ∈ bR`, `b (1 - x) ∈ aR`, and `R` is semiregular (Utumi).  These
give `FibredChain.FibredChainData R` (`DistribSIRegular.data`): `supp a = 1 - c` with `c` the
Baer idempotent of `r(RaR)`; gluing by Baer; comparability from Stephenson plus Nicholson's
criterion (abelian rings are Dedekind finite); coset compactness from left self-injectivity
(`zR = r(l(z))`, Baer on `Σ l(z_i)`).  `R/J` is regular (Utumi), so it suffices that `J = 0`.
If `0 ≠ c ∈ J`, then `l(c)` is essential (Utumi), which yields a nonzero square-zero `t ∈ J`.
In the corner `R ε`, `ε = supp t`, the same hypotheses hold,
`t` is full and in `J`, contradicting `FibredChain.false_of_full`.
-/

/-- **T_100967**: a right distributive, semiprime, left self-injective ring is von Neumann regular. -/
@[dart_ring_theorem]
theorem T_100967 (R : Type u) [Ring R] : P_104.right R ∧ P_11 R ∧ P_80.left R → P_14 R :=
  fun ⟨h104, h11, h80⟩ => DistribSIRegular.isVonNeumannRegular (DistribSIRegular.hyp_of h104 h11 h80)

/-- Mirror of **T_100967**: a left distributive, semiprime, right self-injective ring is von Neumann
regular. -/
theorem T_100967_mirror (R : Type u) [Ring R] : P_104.left R ∧ P_11 R ∧ P_80.right R → P_14 R := by
  rintro ⟨h104, h11, h80⟩
  have := T_100967 Rᵐᵒᵖ ⟨RingProperty.right_op_of_left R h104,
    (SymmetricRingProperty.symmetric_iff' R P_11).mp h11,
    (RingProperty.right_iff_left_op R).mp h80⟩
  exact (SymmetricRingProperty.symmetric_iff' R P_14).mpr this

end DartLean
