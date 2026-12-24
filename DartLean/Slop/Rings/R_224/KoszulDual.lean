module

public import DartLean.Slop.Rings.R_224.KoszulResolution
public import DartLean.Slop.Dimension.InjectiveDimensionDerived
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import DartLean.Slop.Dimension.OsofskyExact
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.Algebra.Homology.LinearYonedaObj

@[expose] public section

/-! # The dual Koszul differentials for induced modules -/

namespace DartLean.R_224

open CategoryTheory CategoryTheory.Limits TensorProduct
open scoped ModuleCat.Algebra ZeroObject

noncomputable def dual₁ : R_224 →ₗ[RowScalars] R_224 × R_224 where
  toFun t := (koszulX * t, koszulY * t)
  map_add' _ _ := by simp [mul_add]
  map_smul' _ _ := by simp [Algebra.mul_smul_comm]

noncomputable def dual₂ : R_224 × R_224 →ₗ[RowScalars] R_224 where
  toFun p := koszulY * p.1 - koszulX * p.2
  map_add' p q := by
    change koszulY * (p.1 + q.1) - koszulX * (p.2 + q.2) = _
    rw [mul_add, mul_add]
    abel
  map_smul' c p := by
    change koszulY * (c • p.1) - koszulX * (c • p.2) = c • (_ - _)
    rw [smul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm]

theorem dual_exact : Function.Exact dual₁ dual₂ := by
  rintro ⟨u, v⟩
  constructor
  · intro h
    obtain ⟨s, hs₁, hs₂⟩ := exists_koszul_mul_of_sub_eq_zero h
    exact ⟨s, Prod.ext hs₁.symm hs₂.symm⟩
  · rintro ⟨s, hs⟩
    rw [← hs]
    change koszulY * (koszulX * s) - koszulX * (koszulY * s) = 0
    rw [← mul_assoc, ← mul_assoc, koszulX_mul_Y, sub_self]

noncomputable abbrev induced (U : ModuleCat.{0} RowScalars) : ModuleCat.{0} R_224 :=
  ModuleCat.of R_224 (R_224 ⊗[RowScalars] U)

noncomputable def dualInduced₁ (U : ModuleCat.{0} RowScalars) :
    induced U →ₗ[RowScalars] induced U × induced U :=
  (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U).toLinearMap.comp (dual₁.rTensor U)

noncomputable def dualInduced₂ (U : ModuleCat.{0} RowScalars) :
    induced U × induced U →ₗ[RowScalars] induced U :=
  (dual₂.rTensor U).comp (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U).symm.toLinearMap

theorem dualInduced_exact (U : ModuleCat.{0} RowScalars) :
    Function.Exact (dualInduced₁ U) (dualInduced₂ U) := by
  let : Module.Flat RowScalars U :=
    (isFlat_iff_flat U).mp (flat_of_vonNeumannRegular (isVonNeumannRegular_pi (fun _ : ℕ => ℚ)) U)
  have hex := Module.Flat.rTensor_exact U dual_exact
  intro p
  let e := TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U
  change (dual₂.rTensor U) (e.symm p) = 0 ↔ p ∈ Set.range fun x => e (dual₁.rTensor U x)
  rw [hex]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, (congrArg e hx).trans (e.apply_symm_apply p)⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, (e.symm_apply_apply _).symm⟩

theorem dualInduced₁_injective (U : ModuleCat.{0} RowScalars) :
    Function.Injective (dualInduced₁ U) := by
  let : Module.Flat RowScalars U :=
    (isFlat_iff_flat U).mp (flat_of_vonNeumannRegular (isVonNeumannRegular_pi (fun _ : ℕ => ℚ)) U)
  refine (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U).injective.comp ?_
  exact Module.Flat.rTensor_preserves_injective_linearMap _ fun _ _ h =>
    koszulX_mul_injective (congrArg Prod.fst h)

/-- The coefficient functional on the induced module. -/
noncomputable def inducedProjection (U : ModuleCat.{0} RowScalars) : induced U →ₗ[RowScalars] U :=
  (TensorProduct.lid RowScalars U).toLinearMap.comp (rowFunctional.rTensor U)

theorem inducedProjection_dual (U : ModuleCat.{0} RowScalars) (p : induced U × induced U) :
    inducedProjection U (dualInduced₂ U p) = 0 := by
  unfold dualInduced₂
  rw [LinearMap.comp_apply]
  generalize (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U).symm p = z
  induction z using TensorProduct.inductionOn with
  | tmul p u =>
    simp only [inducedProjection, LinearMap.comp_apply, LinearMap.rTensor_tmul, dual₂]
    change (TensorProduct.lid RowScalars U) (rowFunctional (koszulY * p.1 - koszulX * p.2) ⊗ₜ u) = 0
    rw [rowFunctional_dual, zero_tmul, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw, add_zero]

theorem dualInduced₁_apply (U : ModuleCat.{0} RowScalars) (p : induced U) :
    dualInduced₁ U p = (koszulX • p, koszulY • p) := by
  induction p using TensorProduct.inductionOn with
  | tmul r u =>
    rw [dualInduced₁, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_toLinearMap, TensorProduct.prodLeft_tmul]
    rfl
  | add p q hp hq => rw [map_add, hp, hq, smul_add, smul_add, Prod.mk_add_mk]

theorem dualInduced₂_apply (U : ModuleCat.{0} RowScalars) (p : induced U × induced U) :
    dualInduced₂ U p = koszulY • p.1 - koszulX • p.2 := by
  let e := TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U
  obtain ⟨z, rfl⟩ := e.surjective p
  have he (z) : dualInduced₂ U (e z) = dual₂.rTensor U z := by
    exact congrArg (dual₂.rTensor U) (e.symm_apply_apply z)
  rw [he]
  induction z using TensorProduct.inductionOn with
  | tmul r u =>
    change dual₂.rTensor U (r ⊗ₜ u) = koszulY •
      (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U (r ⊗ₜ u)).1 -
      koszulX • (TensorProduct.prodLeft RowScalars RowScalars R_224 R_224 U (r ⊗ₜ u)).2
    rw [LinearMap.rTensor_tmul, TensorProduct.prodLeft_tmul]
    change (koszulY * r.1 - koszulX * r.2) ⊗ₜ u = _
    rw [sub_tmul]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq]
    simp only [Prod.fst_add, Prod.snd_add, smul_add]
    abel

noncomputable def evalKoszul0 (U : ModuleCat.{0} RowScalars) :
    ((ModuleCat.of R_224 R_224) ⟶ induced U) ≃ₗ[RowScalars] induced U where
  toFun f := f 1
  invFun x := ModuleCat.ofHom (LinearMap.id.smulRight x)
  left_inv f := ModuleCat.hom_ext <| LinearMap.ext fun r => by
    change r • f 1 = f r
    rw [← map_smul, smul_eq_mul, mul_one]
  right_inv x := one_smul _ x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def evalKoszul1 (U : ModuleCat.{0} RowScalars) :
    ((ModuleCat.of R_224 (R_224 × R_224)) ⟶ induced U) ≃ₗ[RowScalars] induced U × induced U where
  toFun f := (f (1, 0), f (0, 1))
  invFun p := ModuleCat.ofHom ((LinearMap.id.smulRight p.1).coprod (LinearMap.id.smulRight p.2))
  left_inv f := ModuleCat.hom_ext <| LinearMap.ext fun (r, s) => by
    change r • f (1, 0) + s • f (0, 1) = f (r, s)
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1; simp
  right_inv := by
    rintro ⟨p, q⟩
    change ((1 : R_224) • p + (0 : R_224) • q, (0 : R_224) • p + (1 : R_224) • q) = _
    simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def dualObj (U : ModuleCat.{0} RowScalars) : ℕ → ModuleCat.{0} RowScalars
  | 0 => ModuleCat.of RowScalars (induced U)
  | 1 => ModuleCat.of RowScalars (induced U × induced U)
  | 2 => ModuleCat.of RowScalars (induced U)
  | _ + 3 => 0

noncomputable def dualD (U : ModuleCat.{0} RowScalars) :
    ∀ n, dualObj U n ⟶ dualObj U (n + 1)
  | 0 => ModuleCat.ofHom (dualInduced₁ U)
  | 1 => ModuleCat.ofHom (dualInduced₂ U)
  | _ + 2 => 0

theorem dualD_sq (U : ModuleCat.{0} RowScalars) (n : ℕ) :
    dualD U n ≫ dualD U (n + 1) = 0 := by
  rcases n with _ | _ | n
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (dualInduced_exact U (dualInduced₁ U x)).mpr ⟨x, rfl⟩
  · exact comp_zero
  · exact zero_comp

noncomputable def dualCochain (U : ModuleCat.{0} RowScalars) :
    CochainComplex (ModuleCat.{0} RowScalars) ℕ :=
  CochainComplex.of (dualObj U) (dualD U) (dualD_sq U)

noncomputable def dualTermIso (U : ModuleCat.{0} RowScalars) :
    ∀ n, (koszulComplex.linearYonedaObj RowScalars (induced U)).X n ≅ dualObj U n
  | 0 => (evalKoszul0 U).toModuleIso
  | 1 => (evalKoszul1 U).toModuleIso
  | 2 => ((evalKoszul0 U).trans (LinearEquiv.neg (R := RowScalars) (M := induced U))).toModuleIso
  | n + 3 => by
    apply IsZero.iso _ (isZero_zero _)
    apply ModuleCat.isZero_iff_subsingleton.mpr
    change Subsingleton (koszulObj (n + 3) ⟶ induced U)
    exact ⟨fun f g => (isZero_zero (ModuleCat.{0} R_224)).eq_of_src _ _⟩

noncomputable def dualCochainIso (U : ModuleCat.{0} RowScalars) :
    koszulComplex.linearYonedaObj RowScalars (induced U) ≅ dualCochain U :=
  HomologicalComplex.Hom.isoOfComponents (dualTermIso U) (fun i j h => by
    obtain rfl : i + 1 = j := by simpa using h
    rw [show (dualCochain U).d i (i + 1) = dualD U i from CochainComplex.of_d _ _ _]
    simp only [ChainComplex.linearYonedaObj_d, koszulComplex_d]
    rcases i with _ | _ | i
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change ModuleCat.of R_224 R_224 ⟶ induced U at f
      change dualInduced₁ U (f 1) = (f (koszulD₁ (1, 0)), f (koszulD₁ (0, 1)))
      rw [dualInduced₁_apply]
      change (koszulX • f 1, koszulY • f 1) =
        (f (1 * koszulX + 0 * koszulY), f (0 * koszulX + 1 * koszulY))
      simp [← map_smul]
    · apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro f
      change ModuleCat.of R_224 (R_224 × R_224) ⟶ induced U at f
      change dualInduced₂ U (f (1, 0), f (0, 1)) = -f (koszulD₂ 1)
      rw [dualInduced₂_apply]
      change koszulY • f (1, 0) - koszulX • f (0, 1) =
        -f (-(1 * koszulY), 1 * koszulX)
      rw [← map_smul, ← map_smul, ← map_sub, ← map_neg]
      congr 1; simp
    · exact (isZero_zero (ModuleCat.{0} RowScalars)).eq_of_tgt _ _)

theorem dualCochain_d (U : ModuleCat.{0} RowScalars) (n : ℕ) :
    (dualCochain U).d n (n + 1) = dualD U n :=
  CochainComplex.of_d _ _ _

theorem dualCochain_exact_zero (U : ModuleCat.{0} RowScalars) :
    (dualCochain U).ExactAt 0 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 0 1 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change ((dualCochain U).d 0 0).hom.range = ((dualCochain U).d 0 1).hom.ker
  rw [HomologicalComplex.shape _ _ _ (by simp),
    show (dualCochain U).d 0 1 = dualD U 0 from dualCochain_d U 0]
  change LinearMap.range (0 : induced U →ₗ[RowScalars] induced U) = _
  rw [LinearMap.range_zero]
  exact (LinearMap.ker_eq_bot.mpr (dualInduced₁_injective U)).symm

theorem dualCochain_exact_one (U : ModuleCat.{0} RowScalars) :
    (dualCochain U).ExactAt 1 := by
  rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff_range_eq_ker]
  change ((dualCochain U).d 0 1).hom.range = ((dualCochain U).d 1 2).hom.ker
  rw [show (dualCochain U).d 0 1 = dualD U 0 from dualCochain_d U 0,
    show (dualCochain U).d 1 2 = dualD U 1 from dualCochain_d U 1]
  exact (dualInduced_exact U).linearMap_ker_eq.symm

theorem dualCochain_exact_add_three (U : ModuleCat.{0} RowScalars) (n : ℕ) :
    (dualCochain U).ExactAt (n + 3) :=
  HomologicalComplex.ExactAt.of_isZero (isZero_zero _)

noncomputable def dualCochain_homology_two_iso (U : ModuleCat.{0} RowScalars) :
    (dualCochain U).homology 2 ≅ cokernel (dualD U 1) := by
  let S := (dualCochain U).sc' 1 2 3
  have hg : S.g = 0 := dualCochain_d U 2
  have hf : S.f = dualD U 1 := dualCochain_d U 1
  let h := ShortComplex.LeftHomologyData.ofHasCokernel S hg
  exact (dualCochain U).homologyIsoSc' _ _ _ (by simp) (by simp) ≪≫
    h.homologyIso ≪≫ eqToIso (show cokernel S.f = cokernel (dualD U 1) by cases hf; rfl)

theorem inducedProjection_one (U : ModuleCat.{0} RowScalars) (u : U) :
    inducedProjection U (1 ⊗ₜ u) = u := by
  change (TensorProduct.lid RowScalars U) ((rowFunctional.rTensor U) (1 ⊗ₜ u)) = u
  rw [LinearMap.rTensor_tmul, rowFunctional_one, TensorProduct.lid_tmul, one_smul]

/-- Every scalar module is a retract of degree-two Koszul cohomology with induced coefficients. -/
noncomputable def dualCochain_homology_two_retract (U : ModuleCat.{0} RowScalars) :
    Retract U ((dualCochain U).homology 2) := by
  let π := cokernel.π (dualD U 1)
  let p : dualObj U 2 ⟶ U := ModuleCat.ofHom (inducedProjection U)
  let i : U ⟶ dualObj U 2 := ModuleCat.ofHom (TensorProduct.mk RowScalars R_224 U 1)
  have hp : dualD U 1 ≫ p = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact inducedProjection_dual U
  let e := dualCochain_homology_two_iso U
  refine ⟨i ≫ π ≫ e.inv, e.hom ≫ cokernel.desc (dualD U 1) p hp, ?_⟩
  change i ≫ π ≫ e.inv ≫ (e.hom ≫ cokernel.desc (dualD U 1) p hp) = 𝟙 U
  rw [Iso.inv_hom_id_assoc]
  change i ≫ (cokernel.π (dualD U 1) ≫ cokernel.desc (dualD U 1) p hp) = 𝟙 U
  rw [cokernel.π_desc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact inducedProjection_one U

/-- The two Weyl generators increase the scalar global dimension by two. -/
theorem rowScalars_globalDimension_le_of_le_add_two (n : ℕ)
    (h : globalDimension.{0} R_224 ≤ ((n + 2 : ℕ) : WithBot ℕ∞)) :
    globalDimension.{0} RowScalars ≤ n := by
  rw [← tauCeti_globalDimension_eq] at h ⊢
  change CategoryTheory.Abelian.globalDimension (ModuleCat.{0} R_224) ≤ _ at h
  change CategoryTheory.Abelian.globalDimension (ModuleCat.{0} RowScalars) ≤ _
  rw [CategoryTheory.Abelian.globalDimension_le_iff_hasInjectiveDimensionLE] at h ⊢
  intro U
  let G := (linearCoyoneda RowScalars (ModuleCat.{0} R_224)).obj (Opposite.op koszulModule)
  let : G.IsRightAdjoint :=
    (ModuleTensorHom.adjunction (B := RowScalars) koszulModule).isRightAdjoint
  let : Module.Flat RowScalars koszulModule :=
    (isFlat_iff_flat koszulModule).mp
      (flat_of_vonNeumannRegular (isVonNeumannRegular_pi (fun _ : ℕ => ℚ)) koszulModule)
  let e (j : ℕ) : (G.rightDerived j).obj (induced U) ≅ (dualCochain U).homology j :=
    (rightDerivedLinearCoyonedaIsoExt RowScalars koszulModule j).app (induced U) ≪≫
      koszulResolution.extIsoHomologyLinearYonedaObj (R := RowScalars) (induced U) j ≪≫
      HomologicalComplex.homologyMapIso (dualCochainIso U) j
  have h₀ : IsZero (G.obj (induced U)) :=
    (dualCochain_exact_zero U).isZero_homology.of_iso
      ((G.rightDerivedZeroIsoSelf.app (induced U)).symm ≪≫ e 0)
  have h₁ : IsZero ((G.rightDerived 1).obj (induced U)) :=
    (dualCochain_exact_one U).isZero_homology.of_iso (e 1)
  have hhigh (j : ℕ) : IsZero ((G.rightDerived (j + 3)).obj (induced U)) :=
    (dualCochain_exact_add_three U j).isZero_homology.of_iso (e (j + 3))
  let h₂ := G.hasInjectiveDimensionLE_rightDerived_two
    (ModuleTensorHom.injective_obj koszulModule) (h (induced U)) h₀ h₁ hhigh
  let := hasInjectiveDimensionLT_of_iso (e 2) (n + 1)
  exact (dualCochain_homology_two_retract U).hasInjectiveDimensionLT (n + 1)

end DartLean.R_224
