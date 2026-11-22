module

public import DartLean.Slop.RingTheorems.T_100899.NakayamaCS
public import DartLean.RingProperties.P_63.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100899` — Artinian (R) ∧ serial (L) ∧ serial (R) ⟹ CS (R)

**Source.**  Y. Baba and K. Oshiro, *Classical Artinian Rings and Related Topics*, World
Scientific (2009), Theorem 8.1.7, (5) ⟹ (4): over a Nakayama ring (Artinian, serial on both
sides) every quasi-projective module is extending, in particular `R_R` is CS.  The original is
K. Oshiro, *Lifting modules, extending modules and their applications to generalized uniserial
rings*, Hokkaido Math. J. 13 (1984) 339–346.

**Proof.**  (`NakayamaCS.isCSRing_of_fam`, a self-contained elementwise proof that avoids
injective hulls and generalized injectivity.)  Fix complete orthogonal idempotents `eᵢ` with all
`R eᵢ` and `eᵢ R` uniserial (`SerialOre.exists_fam`).  By induction on the one-sided ideal `I`
inside a summand `R g_T`, `g_T = ∑_{m ∈ T} e_m`: a pure `u = e_v u ∈ I` with `R u` of maximal
length splits off, `I = R u ⊕ {y ∈ I | y e_k = 0}`, for any `k` with `·e_k` injective on `R u`;
choosing `k` so that `u e_k R` is largest in the chain `e_v R`, every `u e_m` lies in
`u e_k R`, which gives an idempotent `h₀ = e_k + ∑_{m ≠ k} e_k r_m e_m` with `u ∈ R h₀`,
`R h₀ ≅ R e_k` uniserial and `R g_T = R h₀ ⊕ R g_{T ∖ k}`; induction finishes.  The proof uses
only that the ring is Artinian on the side of the CS conclusion.

Semiprimary in place of Artinian is equivalent over the base (a semiprimary ring serial on both
sides is Artinian on both sides), so the semiprimary form adds nothing. -/

variable {R : Type u} [Ring R]

/-- **T_100899**: Artinian (R) ∧ serial (L) ∧ serial (R) ⟹ CS (R). -/
@[dart_ring_theorem]
theorem T_100899 : P_63.right R ∧ P_77.left R ∧ P_77.right R → P_110.right R := by
  rintro ⟨h63, h77l, h77r⟩
  have : IsArtinianRing Rᵐᵒᵖ := h63
  exact NakayamaCS.P_110_left_of_serial (S := Rᵐᵒᵖ) h77r
    ((P_77.well_defined (RingEquiv.opOp R)) h77l)

/-- Mirror of **T_100899**: Artinian (L) ∧ serial (L) ∧ serial (R) ⟹ CS (L). -/
theorem T_100899_mirror : P_63.left R ∧ P_77.left R ∧ P_77.right R → P_110.left R := by
  rintro ⟨h63, h77l, h77r⟩
  have : IsArtinianRing R := h63
  exact NakayamaCS.P_110_left_of_serial h77l h77r

end DartLean
