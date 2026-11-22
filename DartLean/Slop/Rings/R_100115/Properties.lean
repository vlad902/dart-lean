module

public import DartLean.Slop.Rings.R_100115.Tower

@[expose] public section

namespace DartLean

/-! # `R_100115`: a left PCI domain that is neither right PCI nor a right V-ring

`R_100115` is `R̃ = K̃[t; σ̃, δ̃]` over a countable division ring `K̃` with a non-surjective
endomorphism `σ̃` and a `σ̃`-derivation `δ̃` over which every proper cyclic left `R̃`-module is
divisible.  It answers negatively whether right PCI implies left PCI (Cozzens–Faith, *Simple
Noetherian Rings*, Cambridge Tracts **69** (1975), §7; Damiano, Proc. Amer. Math. Soc. **77**
(1979), p. 13; DaRT `PROP_000147`) and whether a left V-domain is a right V-domain.

This directory is adapted from <https://github.com/vlad902/left-pci-v-domain-not-right-pci-v-domain>,
which contains the paper (`paper/pci_counterexample.tex`) whose numbering the docstrings here
follow.  General API split off from it: `DartLean/Slop/FreeField/Generators.lean` (§3),
`DartLean/Slop/OreExtension/OrePolyCompanion.lean` (§2.1), `DartLean/Slop/Rings/R_100115/OrePolyPCI.lean` (Propositions 2.2,
2.3) and `VRingCountable.not_P_75_left_of_countable` in `DartLean/Slop/Socle/VRingCountable.lean`
(Lemma 2.4).

* **Theorem 2.5** (`exists_isCFClosed_not_surjective`, `Tower.lean`, via Construction 5.1 in the
  fixed-symbol variant of Remark 5.2, with `k = ℚ`; Section 4 is `Adjoin.lean`).
* **Proposition 2.2**: `OrePoly.P_147_left_of_isCFClosed` — `R̃` is left PCI.
* **Proposition 2.3**: `OrePoly.not_P_147_right_of_not_surjective` — `R̃` is not right PCI.
* **Lemma 2.4**: `OrePoly.not_P_75_right_of_not_surjective` — `R̃` is not a right V-ring.
* `OrePoly.P_87_right` — `R̃` is right coherent (as is every `K[t; σ, δ]` over a division ring).

The *Proof of the Main Theorem* in §5 is `exists_P_147_left_not_right`; Corollary 5.3 (1) is
`not_forall_P_147_right_imp_left` and Corollary 5.3 (3) is `not_forall_P_75_left_imp_right`.
-/

namespace R_100115

open OrePoly

/-- **Main Theorem (Theorem 1.1)**, parts (1)–(2), with `k = ℚ`: `R̃ = K̃[t; σ̃, δ̃]` is a domain
which is left PCI (Proposition 2.2), not right PCI (Proposition 2.3) and not a right V-ring
(Lemma 2.4); `K̃, σ̃, δ̃` come from Theorem 2.5. This is the *Proof of the Main Theorem* in §5. -/
theorem exists_P_147_left_not_right :
    ∃ (R : Type) (_ : Ring R), IsDomain R ∧ P_147.left R ∧ ¬ P_147.right R ∧ ¬ P_75.right R := by
  obtain ⟨K, _, σ, δ, hK, hσ, hcf⟩ := exists_isCFClosed_not_surjective
  exact ⟨OrePoly δ, inferInstance, isDomain_of_injective δ σ.injective,
    P_147_left_of_isCFClosed δ hcf, not_P_147_right_of_not_surjective δ hσ,
    not_P_75_right_of_not_surjective δ hσ⟩

/-- **Corollary 5.3 (1)** (the last sentence of the Main Theorem): a right PCI ring need not be
left PCI — take `R̃ᵐᵒᵖ` (Cozzens–Faith §7, Damiano p. 13; DaRT `PROP_000147`). -/
theorem not_forall_P_147_right_imp_left :
    ¬ ∀ (R : Type) [Ring R], P_147.right R → P_147.left R := by
  intro h
  obtain ⟨R, _, _, hl, hr, _⟩ := exists_P_147_left_not_right
  apply hr
  rw [RingProperty.right_iff_left_op]
  exact h Rᵐᵒᵖ ((RingProperty.left_iff_right_op R).1 hl)

/-- **Corollary 5.3 (3)**: a left V-domain need not be a right V-domain — `R̃` itself (a left PCI
domain is a left V-domain, Main Theorem (1); Boyle–Goodearl, Jain–Lam–Leroy §6). -/
theorem not_forall_P_75_left_imp_right :
    ¬ ∀ (R : Type) [Ring R], IsDomain R → P_75.left R → P_75.right R := by
  intro h
  obtain ⟨R, _, hd, hl, _, hv⟩ := exists_P_147_left_not_right
  exact hv (h R hd (T_382 hl).2.1)

end R_100115

end DartLean
