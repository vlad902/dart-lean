/-
Copyright (c) 2025 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import MathlibPRs.PR29558.RingTheory.GlobalDimension
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.LocalProperties.ProjectiveDimension

/-!
# Global dimension as a supremum over localizations

Delta of mathlib4 PR #31999 on top of PR #29558's `Mathlib/RingTheory/GlobalDimension.lean`.
-/

@[expose] public section

universe v u

open CategoryTheory

section GlobalDimension

variable (R : Type u) [CommRing R]

open Abelian

/-- Global dimension is invariant of universe level when assume ring itself small. -/
lemma globalDimension_eq_of_small [Small.{v} R] :
    globalDimension.{v} R = globalDimension.{u} R := by
  apply le_antisymm
  · rw [globalDimension_eq_sup_projectiveDimension_finite]
    simp only [iSup_le_iff]
    intro M hM
    have := Module.Finite.small.{u} R M
    let e : M ≃ₗ[R] ModuleCat.of R (Shrink.{u} M) := (Shrink.linearEquiv R M).symm
    rw [ModuleCat.projectiveDimension_eq_of_linearEquiv e]
    exact le_iSup _ _
  · rw [globalDimension_eq_sup_projectiveDimension_finite]
    simp only [iSup_le_iff]
    intro M hM
    have := Module.Finite.small.{v} R M
    let e : M ≃ₗ[R] ModuleCat.of R (Shrink.{v} M) := (Shrink.linearEquiv R M).symm
    rw [ModuleCat.projectiveDimension_eq_of_linearEquiv e]
    exact le_iSup _ _

universe u' in
attribute [local instance] RingHomInvPair.of_ringEquiv in
lemma globalDimension_eq_of_ringEquiv (R' : Type u') [CommRing R']
    (e : R ≃+* R') : globalDimension.{u} R = globalDimension.{u'} R' := by
  apply le_antisymm
  · rw [globalDimension_eq_sup_projectiveDimension_finite]
    simp only [iSup_le_iff]
    intro M hM
    have : Small.{u'} R := Small.mk' e.toEquiv
    have := Module.Finite.small.{u'} R M
    let : Module R' (Shrink.{u'} M) := Module.compHom _ e.symm.toRingHom
    let e' : (ModuleCat.of R' (Shrink.{u'} M)) ≃ₛₗ[RingHomClass.toRingHom e.symm] M  := {
      __ := (Shrink.linearEquiv R M)
      map_smul' r m := map_smul (Shrink.linearEquiv R M) (e.symm r) _ }
    rw [← ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e.symm e']
    exact le_iSup _ _
  · rw [globalDimension_eq_sup_projectiveDimension_finite]
    simp only [iSup_le_iff]
    intro M hM
    have : Small.{u} R' := Small.mk' e.symm.toEquiv
    have := Module.Finite.small.{u} R' M
    let : Module R (Shrink.{u} M) := Module.compHom _ e.toRingHom
    let e' : (ModuleCat.of R (Shrink.{u} M)) ≃ₛₗ[RingHomClass.toRingHom e] M  := {
      __ := (Shrink.linearEquiv R' M)
      map_smul' r m := map_smul (Shrink.linearEquiv R' M) (e r) _ }
    rw [← ModuleCat.projectiveDimension_eq_of_semiLinearEquiv e e']
    exact le_iSup _ _

variable {R} in
lemma globalDimension_localization_le [Small.{v} R] (S : Submonoid R) :
    globalDimension.{v} (Localization S) ≤ globalDimension.{v} R := by
  simp only [iSup_le_iff, globalDimension]
  intro M
  let : Module R M := Module.compHom M (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) M := IsScalarTower.of_compHom _ _ _
  apply (le_of_eq_of_le _ (ModuleCat.projectiveDimension_le_projectiveDimension_of_isLocalizedModule
    S (ModuleCat.of R M))).trans (le_iSup _ (ModuleCat.of R M))
  have := isLocalizedModule_id S M (Localization S)
  exact (projectiveDimension_eq_of_iso (LinearEquiv.extendScalarsOfIsLocalization S (Localization S)
    (IsLocalizedModule.linearEquiv S ((ModuleCat.of R M).localizedModuleMkLinearMap S)
    LinearMap.id)).symm.toModuleIso)

lemma globalDimension_eq_iSup_loclization_prime [Small.{v} R] [IsNoetherianRing R] :
    globalDimension.{v} R =
    ⨆ (p : PrimeSpectrum R), globalDimension.{v} (Localization.AtPrime p.asIdeal) := by
  apply le_antisymm
  · simp only [globalDimension_eq_sup_projectiveDimension_finite, iSup_le_iff]
    intro M fin
    simp only [M.projectiveDimension_eq_iSup_localizedModule_prime, iSup_le_iff]
    intro p
    exact (le_iSup _ (M.localizedModule p.asIdeal.primeCompl)).trans
      (le_iSup (fun (p : PrimeSpectrum R) ↦ globalDimension (Localization.AtPrime p.asIdeal)) p)
  · exact iSup_le_iff.mpr (fun p ↦ globalDimension_localization_le p.asIdeal.primeCompl)

lemma globalDimension_eq_iSup_loclization_maximal [Small.{v} R] [IsNoetherianRing R] :
    globalDimension.{v} R =
    ⨆ (p : MaximalSpectrum R), globalDimension.{v} (Localization.AtPrime p.asIdeal) := by
  apply le_antisymm
  · simp only [globalDimension_eq_sup_projectiveDimension_finite, iSup_le_iff]
    intro M fin
    simp only [M.projectiveDimension_eq_iSup_localizedModule_maximal, iSup_le_iff]
    exact fun m ↦ (le_iSup _ (M.localizedModule m.asIdeal.primeCompl)).trans
      (le_iSup (fun (p : MaximalSpectrum R) ↦ globalDimension (Localization.AtPrime p.asIdeal)) m)
  · exact iSup_le_iff.mpr (fun m ↦ globalDimension_localization_le m.asIdeal.primeCompl)

end GlobalDimension
