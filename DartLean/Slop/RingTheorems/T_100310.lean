module

public import DartLean.Slop.ChainConditions.BassTheoremP
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_176.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100310` — a right hereditary ring is right semi-Noetherian

**Citation** (`T_100310/CITE.yaml`): A. A. Tuganbaev, *Seminoetherian modules over non-primitive
HNP rings*, arXiv:2601.23099 (2026), Remarks 4.6–4.7: every nonzero projective module has a
maximal submodule, so over a right hereditary ring `A_A` (all of whose nonzero submodules are
projective) is a max module, i.e. `A` is right semi-Noetherian.

The statement is exactly the entry (side `3 ⟹ 3`), with its mirror `T_100310_left`; no
generalization.  Proof: a nonzero left ideal `N` is projective (`P_70`), so by Bass
(`exists_isCoatom_of_projective`, Lam *FCNR* (24.7)) it has a maximal submodule, which is a
left ideal maximal below `N`. -/

variable {R : Type u} [Ring R]

/-- Mirror of `T_100310` (left-handed form): *left hereditary ⟹ left semi-Noetherian*. -/
theorem T_100310_left : P_70.left R → P_176.left R := by
  intro h N hN
  have : Module.Projective R N := h N
  have : Nontrivial N := Submodule.nontrivial_iff_ne_bot.mpr hN
  obtain ⟨K, hK⟩ := exists_isCoatom_of_projective (R := R) N
  have hcm : ∀ K' : Submodule R N, Submodule.comap N.subtype (K'.map N.subtype) = K' :=
    fun K' => Submodule.comap_map_eq_of_injective N.injective_subtype K'
  refine ⟨K.map N.subtype, Submodule.map_subtype_le _ _, fun hKN => hK.1 ?_, fun G' h1 h2 => ?_⟩
  · rw [← hcm K, hKN, Submodule.comap_subtype_self]
  · have hle : K ≤ Submodule.comap N.subtype G' := by
      rw [← hcm K]
      exact Submodule.comap_mono h1
    have hmc : (Submodule.comap N.subtype G').map N.subtype = G' := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr h2]
    rcases hle.lt_or_eq with hlt | heq
    · right
      rw [← hmc, hK.2 _ hlt, Submodule.map_subtype_top]
    · left
      rw [← hmc, ← heq]

/-- **T_100310** (DaRT side codes `3 ⟹ 3`): *right hereditary ⟹ right semi-Noetherian*. -/
@[dart_ring_theorem]
theorem T_100310 : P_70.right R → P_176.right R :=
  T_100310_left (R := Rᵐᵒᵖ)

end DartLean
