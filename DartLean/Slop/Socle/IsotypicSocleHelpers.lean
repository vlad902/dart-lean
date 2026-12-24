module

public import DartLean.Slop.Socle.Socle
public import DartLean.Slop.RingTheorems.T_102553
public import DartLean.Slop.Injectivity.OsofskySmith
public import DartLean.Slop.Modules.FinitelyCogenerated
public import Mathlib.RingTheory.SimpleModule.Isotypic

@[expose] public section

universe u

namespace DartLean
namespace IsotypicSocle

open SICountableSocle

variable {A : Type u} [Ring A]

/-! # Isotypic-component socle helpers

Used by `T_102459` and `T_102390`.

Both rules reduce, in `A = Rᵐᵒᵖ`, to showing that every isotypic component of the left socle
of `A` is finitely generated, and then assembling the finitely generated socle from the finite
list of isotypic components (supplied by `RightSIFgSocle.finite_isotypicComponents`). -/

/-- Every isotypic component of a module is simple if no two independent simple submodules of
the same type can occur. -/
theorem isotypicComponent_simple_of_false
    (hfalse : ∀ {S T : Ideal A}, IsSimpleModule A S → IsSimpleModule A T →
      Disjoint S T → (S ≃ₗ[A] T) → False)
    (c : isotypicComponents A A) : IsSimpleModule A c.val := by
  classical
  have hc_le : c.val ≤ Ring.socle A := by
    rw [socle_eq_sSup_isotypicComponents]
    exact le_sSup c.property
  have hc_ne : c.val ≠ ⊥ := (bot_lt_isotypicComponents c.property).ne'
  have hc_ss : IsSemisimpleModule A c.val :=
    isSemisimpleModule_of_le (isSemisimpleModule_socle A) hc_le
  obtain ⟨S, hS, hcS⟩ := c.property
  have hIso : IsIsotypicOfType A c.val S := by
    rw [hcS]
    exact IsIsotypicOfType.isotypicComponent A A S
  rw [isSimpleModule_iff_isAtom]
  refine ⟨hc_ne, fun K hK => ?_⟩
  by_contra hKne
  have hKle : K ≤ c.val := le_of_lt hK
  obtain ⟨m, hmK, hmS⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule hc_ss hKle hKne
  obtain ⟨D, hDc, hKD, hdisjKD⟩ :=
    exists_compl_le_of_isSemisimpleModule hc_ss hKle (le_refl c.val)
  have hDne : D ≠ ⊥ := by
    intro hDbot
    apply hK.ne
    rw [← hKD, hDbot, sup_bot_eq]
  obtain ⟨n, hnD, hnS⟩ :=
    exists_isSimpleModule_le_of_le_isSemisimpleModule hc_ss hDc hDne
  have hmc : m ≤ c.val := hmK.trans hKle
  have hnc : n ≤ c.val := hnD.trans hDc
  let : IsSimpleModule A S := hS
  let : IsSimpleModule A m := hmS
  let : IsSimpleModule A n := hnS
  obtain ⟨em⟩ := (isIsotypicOfType_submodule_iff.mp hIso) m hmc
  obtain ⟨en⟩ := (isIsotypicOfType_submodule_iff.mp hIso) n hnc
  have hdisj : Disjoint m n := hdisjKD.mono hmK hnD
  exact hfalse hmS hnS hdisj (em.trans en.symm)

/-- Once every isotypic component of the left regular module is finitely generated and there
are finitely many of them, the left socle is finitely generated. -/
theorem fg_socle_of_finite_isotypic (hfin : (isotypicComponents A A).Finite)
    (hcomp : ∀ c : isotypicComponents A A, c.val.FG) : (Ring.socle A).FG := by
  classical
  rw [socle_eq_sSup_isotypicComponents, sSup_eq_iSup']
  have : Finite (isotypicComponents A A) := hfin
  exact Submodule.fg_iSup _ hcomp

end IsotypicSocle
end DartLean
