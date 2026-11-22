module

public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101005` — left FPF ∧ left semi-Artinian ⟹ finitely generated left socle

No citation: this project's own proof. The FPF literature (Faith–Page, *FPF
Ring Theory*, 1984) does not treat semi-Artinian rings, and no published source was found.

**Proof** (`FPFSocle.fg_socle_of_P_177`, in `DartLean/Slop/FPF/FPFSocleFinite.lean`).
1. *No infinite independent family* (`FPFSocle.false_of_proj_family`).  For an independent sequence
   of nonzero two-sided ideals `I j`, the FPF test on `R ⧸ I_E × R ⧸ I_{ℕ∖E}` gives `b_E` acting on
   the right as the projection onto `⨁_{j∈E} I j`. Modulo `A = {y | I y = 0}` these are central
   idempotents with `b_E ∉ A` for `E ≠ ∅`. Take by Zorn a left ideal `L ⊇ A` maximal with no `b_E`
   (`E` infinite) in it; semi-Artinian gives `M ⊋ L` with `M / L` simple, so some `b_E ∈ M`.
   Splitting off disjoint infinite `E₁, E₂ ⊆ E`, `M = L + R b_{E₁}` and `b_{E₂} ∈ L`:
   contradiction. So there is no infinite direct sum of nonzero two-sided ideals.
2. *F.g. socle* (`FPFSocle.fg_socle`): a left FPF ring with no infinite independent family of
   nonzero f.g. two-sided ideals in its left socle has f.g. left socle. Every nonzero two-sided
   ideal `K` inside the socle contains a nonzero f.g. two-sided ideal: for a minimal left ideal
   `σ ≤ K`, a nonzero sub-bimodule `B ≤ Hom_R(σ, K)` of least `End(σ)`-dimension is
   finite-dimensional, since otherwise `CoreFreeFunctional.exists_coreFree_functional` gives a
   hyperplane of `B` containing no nonzero sub-bimodule, and the FPF test on the resulting
   core-free cyclic module bounds `dim B`. A maximal independent family of such ideals is finite.
   Its sum `A₀` meets every nonzero two-sided ideal of the socle, so a complement `L` of `A₀` in
   the socle is core-free, and the FPF test gives `soc = ∑ₖ A₀ yₖ`.

Step 1 works equally for *right* semi-Artinian rings (`FPFSocle.no_infinite_indep_of_right`), so
`FPFSocle.fg_socle_of_P_177` also proves the `177 (R)` row (T_100998).
-/

variable {R : Type u} [Ring R]

/-- **T_101005** (side codes `2:79 ∧ 2:177 ⟹ 2:99`). -/
@[dart_ring_theorem]
theorem T_101005 : P_79.left R ∧ P_177.left R → P_99.left R :=
  fun ⟨h79, h177⟩ => FPFSocle.fg_socle_of_P_177 h79 (Or.inl h177)

/-- **T_101005, mirror** (side codes `3:79 ∧ 3:177 ⟹ 3:99`). -/
theorem T_101005_right : P_79.right R ∧ P_177.right R → P_99.right R :=
  fun ⟨h79, h177⟩ => T_101005 (R := Rᵐᵒᵖ) ⟨h79, h177⟩

end DartLean
