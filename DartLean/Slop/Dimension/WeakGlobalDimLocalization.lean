module

public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

/-!
# Weak global dimension does not increase under localization

* `hasFlatDimensionLT_of_iso` : flat dimension `< n` is invariant under isomorphism.
* `hasFlatDimensionLT_succ_iff_ker` : `HasFlatDimensionLT (n+1)` with the kernel taken as
  `LinearMap.ker` instead of the categorical kernel.
* `hasFlatDimensionLT_of_isLocalizedModule` : if `g : N → M` is a localization at `S`, then
  `fd_{S⁻¹R} M < n` whenever `fd_R N < n` (localization is exact and preserves flatness).
* `weakGlobalDim_localization_le` : `w.gl.dim S⁻¹R ≤ n` whenever `w.gl.dim R ≤ n`.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace DartLean

section Ring

variable {R : Type u} [Ring R]

/-- Flat dimension `< n` is invariant under isomorphism. -/
theorem hasFlatDimensionLT_of_iso (n : ℕ) :
    ∀ {M N : ModuleCat.{u} R}, (M ≅ N) → HasFlatDimensionLT n M → HasFlatDimensionLT n N := by
  induction n with
  | zero => exact fun e h ↦ IsZero.of_iso h e.symm
  | succ n ih =>
    intro M N e ⟨F, f, hF, hf, hk⟩
    exact ⟨F, f ≫ e.hom, hF, epi_comp _ _, ih (kernelCompMono f e.hom).symm hk⟩

/-- `HasFlatDimensionLT (n+1)` with the kernel as a `LinearMap.ker`. -/
theorem hasFlatDimensionLT_succ_iff_ker (n : ℕ) (M : ModuleCat.{u} R) :
    HasFlatDimensionLT (n + 1) M ↔ ∃ (F : ModuleCat.{u} R) (f : F ⟶ M), IsFlat R F ∧
      Function.Surjective f.hom ∧ HasFlatDimensionLT n (ModuleCat.of R (LinearMap.ker f.hom)) := by
  constructor
  · rintro ⟨F, f, hF, hf, hk⟩
    exact ⟨F, f, hF, (ModuleCat.epi_iff_surjective f).mp hf,
      hasFlatDimensionLT_of_iso n (ModuleCat.kernelIsoKer f) hk⟩
  · rintro ⟨F, f, hF, hf, hk⟩
    exact ⟨F, f, hF, (ModuleCat.epi_iff_surjective f).mpr hf,
      hasFlatDimensionLT_of_iso n (ModuleCat.kernelIsoKer f).symm hk⟩

end Ring

section CommRing

variable {R : Type u} [CommRing R] (S : Submonoid R)

/-- **Localization preserves flat dimension bounds**: if `g : N → M` is a localization at `S`
(`M` an `S⁻¹R`-module) and `fd_R N < n`, then `fd_{S⁻¹R} M < n`. -/
theorem hasFlatDimensionLT_of_isLocalizedModule (n : ℕ) :
    ∀ (N : ModuleCat.{u} R) (M : Type u) [AddCommGroup M] [Module (Localization S) M] [Module R M]
      [IsScalarTower R (Localization S) M] (g : N →ₗ[R] M) [IsLocalizedModule S g],
      HasFlatDimensionLT n N → HasFlatDimensionLT n (ModuleCat.of (Localization S) M) := by
  induction n with
  | zero =>
    intro N M _ _ _ _ g _ h
    have : Subsingleton N := ModuleCat.isZero_iff_subsingleton.mp h
    have : Subsingleton M := ⟨fun m m' ↦ by
      obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S g m
      obtain ⟨⟨x', s'⟩, rfl⟩ := IsLocalizedModule.mk'_surjective S g m'
      simp [Subsingleton.elim x 0, Subsingleton.elim x' 0]⟩
    exact ModuleCat.isZero_of_subsingleton _
  | succ n ih =>
    intro N M _ _ _ _ g _ h
    obtain ⟨F, f, hF, hf, hk⟩ := (hasFlatDimensionLT_succ_iff_ker n N).mp h
    let φ : LocalizedModule S F →ₗ[Localization S] M :=
      (IsLocalizedModule.map S (LocalizedModule.mkLinearMap S F) g f.hom).extendScalarsOfIsLocalization
        S (Localization S)
    refine (hasFlatDimensionLT_succ_iff_ker n _).mpr
      ⟨ModuleCat.of (Localization S) (LocalizedModule S F), ModuleCat.ofHom φ, ?_, ?_, ?_⟩
    · have : Module.Flat R F := (isFlat_iff_flat F).mp hF
      have hfl : IsFlat (Localization S) (LocalizedModule S F) :=
        (isFlat_iff_flat (LocalizedModule S F)).mpr inferInstance
      exact @hfl
    · exact IsLocalizedModule.map_surjective S _ _ f.hom hf
    · let e : Submodule.localized' (Localization S) S (LocalizedModule.mkLinearMap S F)
          (LinearMap.ker f.hom) ≃ₗ[Localization S] LinearMap.ker φ :=
        LinearEquiv.ofEq _ _ (LinearMap.localized'_ker_eq_ker_localizedMap (Localization S) S
          (LocalizedModule.mkLinearMap S F) g f.hom)
      have : IsLocalizedModule S ((e.restrictScalars R).toLinearMap ∘ₗ
          Submodule.toLocalized' (Localization S) S (LocalizedModule.mkLinearMap S F)
            (LinearMap.ker f.hom)) :=
        IsLocalizedModule.of_linearEquiv S _ (e.restrictScalars R)
      exact ih (ModuleCat.of R (LinearMap.ker f.hom)) (LinearMap.ker φ)
        ((e.restrictScalars R).toLinearMap ∘ₗ
          Submodule.toLocalized' (Localization S) S (LocalizedModule.mkLinearMap S F)
            (LinearMap.ker f.hom)) hk

/-- **Weak global dimension does not increase under localization.** -/
theorem weakGlobalDim_localization_le {n : ℕ} (h : weakGlobalDim R ≤ n) :
    weakGlobalDim (Localization S) ≤ n := by
  rw [weakGlobalDim_le_natCast_iff] at h ⊢
  intro M
  let : Module R M := Module.compHom M (algebraMap R (Localization S))
  have : IsScalarTower R (Localization S) M := IsScalarTower.of_compHom _ _ _
  have := isLocalizedModule_id S M (Localization S)
  exact hasFlatDimensionLT_of_isLocalizedModule S (n + 1) (ModuleCat.of R M) M LinearMap.id (h _)

end CommRing

end DartLean
