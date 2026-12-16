module

public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import Mathlib.RingTheory.OreLocalization.Ring

@[expose] public section

/-! # Descent of a global dimension bound along Ore localizations -/

namespace DartLean

open CategoryTheory CategoryTheory.Limits

universe u

variable {R : Type u} [Ring R]

theorem hasInjectiveDimensionLT_rightDual_prod
    {L₁ L₂ : Type u} [AddCommGroup L₁] [Module R L₁]
    [AddCommGroup L₂] [Module R L₂] (k : ℕ)
    (h₁ : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R L₁)) k)
    (h₂ : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R L₂)) k) :
    HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R (L₁ × L₂))) k := by
  let i := LinearMap.inl R L₁ L₂
  let p := LinearMap.snd R L₁ L₂
  have hex : Function.Exact i p := by
    rintro ⟨a, b⟩
    change b = 0 ↔ ∃ z, (z, 0) = (a, b)
    constructor
    · rintro rfl
      exact ⟨a, rfl⟩
    · rintro ⟨z, h⟩
      exact (congrArg Prod.snd h).symm
  have hS := dualShortComplex_shortExact i p hex.apply_apply_eq_zero
    (fun a b e ↦ congrArg Prod.fst e) hex (fun b ↦ ⟨(0, b), rfl⟩)
  exact hS.hasInjectiveDimensionLT_X₂ k h₂ h₁

/-- An embedding into a module whose character module has injective dimension at most `n`
improves a finite ambient upper bound `n + 1` for finitely generated modules. -/
theorem hasProjectiveDimensionLT_of_injective_into
    [IsNoetherianRing R] (n : ℕ) {M L : Type u}
    [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup L] [Module R L]
    (i : M →ₗ[R] L) (hi : Function.Injective i)
    (hR : globalDimension.{u} R ≤ (↑(n + 1) : WithBot ℕ∞))
    (hL : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R L)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1) := by
  let Q := L ⧸ LinearMap.range i
  let p : L →ₗ[R] Q := (LinearMap.range i).mkQ
  have hex : Function.Exact i p := by
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
  have hS := dualShortComplex_shortExact i p hex.apply_apply_eq_zero hi hex
    (Submodule.mkQ_surjective _)
  have hQ : HasFlatDimensionLT ((n + 1) + 1) (ModuleCat.of R Q) :=
    (weakGlobalDim_le_natCast_iff R (n + 1)).mp
      (hR.trans' (weakGlobalDim_le_globalDimension R)) _
  exact hasProjectiveDimensionLT_of_rightDual n M
    (hS.hasInjectiveDimensionLT_X₃ (n + 1) hL
      (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT _ _ hQ))

theorem hasFlatDimensionLT_of_iso (k : ℕ) {M N : ModuleCat.{u} R}
    (e : M ≅ N) (h : HasFlatDimensionLT k M) : HasFlatDimensionLT k N := by
  cases k with
  | zero => exact h.of_iso e.symm
  | succ k =>
    obtain ⟨F, f, hf, hepi, hk⟩ := h
    exact ⟨F, f ≫ e.hom, hf, inferInstance,
      hasFlatDimensionLT_of_iso k (kernelCompMono f e.hom).symm hk⟩

section RestrictScalars

variable {S : Type u} [Ring S] (f : R →+* S)

theorem isFlat_restrictScalars (M : ModuleCat.{u} S)
    (hS : IsFlat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)))
    (hM : IsFlat S M) : IsFlat R ((ModuleCat.restrictScalars f).obj M) := by
  intro l r x hx
  obtain ⟨k, a, y, hxy, ha⟩ := hM (f := fun i ↦ f (r i)) (x := x) hx
  have H (j : Fin k) := hS (f := r) (x := fun i ↦ a i j) (ha j)
  choose ks b z hab hb using H
  refine isTrivialRelation_of_fintype (κ := Σ j : Fin k, Fin (ks j))
    (fun i j ↦ b j.1 i j.2) (fun j ↦ (show S from z j.1 j.2) • y j.1) ?_ (fun j ↦ hb j.1 j.2)
  intro i
  rw [hxy i, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change a i j • y j = ∑ q, f (b j i q) • ((show S from z j q) • y j)
  have heq : a i j = ∑ q, f (b j i q) * (show S from z j q) := hab j i
  rw [heq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact mul_smul (f (b j i q)) (z j q) (y j)

theorem hasFlatDimensionLT_restrictScalars
    (hS : IsFlat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)))
    (k : ℕ) (M : ModuleCat.{u} S) (h : HasFlatDimensionLT k M) :
    HasFlatDimensionLT k ((ModuleCat.restrictScalars f).obj M) := by
  induction k generalizing M with
  | zero =>
    have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr this
  | succ k ih =>
    obtain ⟨F, g, hg, hepi, hk⟩ := h
    let G := ModuleCat.restrictScalars.{u} f
    have hsurj := (ModuleCat.epi_iff_surjective g).mp hepi
    have ep : Epi (G.map g) := (ModuleCat.epi_iff_surjective _).mpr
      hsurj
    refine ⟨G.obj F, G.map g, isFlat_restrictScalars f F hS hg, ep, ?_⟩
    exact hasFlatDimensionLT_of_iso k (PreservesKernel.iso G g) (ih _ hk)

end RestrictScalars

theorem isFlat_of_common_right_denominators {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Injective f)
    (hden : ∀ (k : ℕ) (b : Fin k → S), ∃ (d : S), IsUnit d ∧
      ∃ (a : Fin k → R), ∀ i, b i * d = f (a i)) :
    IsFlat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) := by
  intro l r b h
  let b' : Fin l → S := b
  obtain ⟨d, ⟨v, rfl⟩, a, ha⟩ := hden l b'
  have h' : ∑ i, f (r i) * b' i = 0 := h
  refine ⟨1, fun i _ ↦ a i, fun _ ↦ (↑v⁻¹ : S), ?_, fun _ ↦ ?_⟩
  · intro i
    change b' i = ∑ _ : Fin 1, f (a i) * (↑v⁻¹ : S)
    rw [Fin.sum_univ_one, ← ha i, mul_assoc, Units.mul_inv, mul_one]
  · apply hf
    rw [map_sum, map_zero]
    simp only [map_mul, ← ha, ← mul_assoc, ← Finset.sum_mul, h', zero_mul]

/-- Clearing a single right denominator at a time suffices for flatness. -/
theorem isFlat_of_right_denominators {S : Type u} [Ring S] (f : R →+* S)
    (hf : Function.Injective f)
    (hden : ∀ b : S, ∃ d : R, IsUnit (f d) ∧ ∃ a : R, b * f d = f a) :
    IsFlat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) := by
  classical
  refine isFlat_of_common_right_denominators f hf fun k b ↦ ?_
  have h (s : Finset (Fin k)) :
      ∃ d : R, IsUnit (f d) ∧ ∀ i ∈ s, ∃ a : R, b i * f d = f a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by simp, by simp⟩
    | insert j s _ ih =>
      obtain ⟨d, hd, ha⟩ := ih
      obtain ⟨e, he, a, hja⟩ := hden (b j * f d)
      refine ⟨d * e, by rw [map_mul]; exact hd.mul he, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ⟨a, by rw [map_mul, ← mul_assoc, hja]⟩
      · obtain ⟨c, hc⟩ := ha i hi
        exact ⟨c * e, by rw [map_mul, ← mul_assoc, hc, map_mul]⟩
  obtain ⟨d, hd, h⟩ := h Finset.univ
  choose a ha using fun i ↦ h i (Finset.mem_univ i)
  exact ⟨f d, hd, a, ha⟩

open OreLocalization

/-- The numerator map into the localization of a left module. -/
def oreModuleNumerator (T : Submonoid R) [OreSet T] (M : ModuleCat.{u} R) :
    M →ₗ[R] (ModuleCat.restrictScalars (numeratorRingHom (S := T))).obj
      (ModuleCat.of (OreLocalization T R) (OreLocalization T M)) where
  toFun x := x /ₒ (1 : T)
  map_add' x y := (add_oreDiv (r := x) (r' := y)).symm
  map_smul' r x := by
    change (r • x) /ₒ (1 : T) = (r /ₒ (1 : T)) • (x /ₒ (1 : T))
    rw [oreDiv_one_smul, smul_oreDiv_one]

theorem exists_denominator_smul_eq_zero (T : Submonoid R) [OreSet T]
    (M : ModuleCat.{u} R) (x : M) (h : oreModuleNumerator T M x = 0) :
    ∃ t : T, (t : R) • x = 0 := by
  change x /ₒ (1 : T) = 0 at h
  rw [← zero_oreDiv (1 : T), oreDiv_eq_iff] at h
  obtain ⟨u, v, huv, heq⟩ := h
  have hv : (u : R) = v := by simpa using heq
  exact ⟨u, by simpa [hv] using huv.symm⟩

/-- A pair of left Ore localizations with jointly trivial torsion improves an ambient global
dimension bound by one, provided the two localizations are flat as left modules and satisfy the
improved bound. -/
theorem globalDimension_le_of_ore_localizations [IsNoetherianRing R]
    (n : ℕ) (T U : Submonoid R) [OreSet T] [OreSet U]
    (hR : globalDimension.{u} R ≤ (↑(n + 1) : WithBot ℕ∞))
    (hT : globalDimension.{u} (OreLocalization T R) ≤ n)
    (hU : globalDimension.{u} (OreLocalization U R) ≤ n)
    (hflatT : IsFlat R ((ModuleCat.restrictScalars (numeratorRingHom (S := T))).obj
      (ModuleCat.of (OreLocalization T R) (OreLocalization T R))))
    (hflatU : IsFlat R ((ModuleCat.restrictScalars (numeratorRingHom (S := U))).obj
      (ModuleCat.of (OreLocalization U R) (OreLocalization U R))))
    (hjoint : ∀ (M : ModuleCat.{u} R) (x : M) (t : T) (s : U),
      (t : R) • x = 0 → (s : R) • x = 0 → x = 0) :
    globalDimension.{u} R ≤ n := by
  apply globalDimension_le_natCast_of_quotients R n
  intro I
  let M := ModuleCat.of R (Shrink.{u} (R ⧸ I))
  let i := (oreModuleNumerator T M).prod (oreModuleNumerator U M)
  have hi : Function.Injective i := by
    apply (injective_iff_map_eq_zero i).mpr
    intro x hx
    obtain ⟨t, ht⟩ := exists_denominator_smul_eq_zero T M x (congrArg Prod.fst hx)
    obtain ⟨s, hs⟩ := exists_denominator_smul_eq_zero U M x (congrArg Prod.snd hx)
    exact hjoint M x t s ht hs
  have ht := hasFlatDimensionLT_restrictScalars (numeratorRingHom (S := T)) hflatT
    (n + 1) (ModuleCat.of (OreLocalization T R) (OreLocalization T M))
    ((weakGlobalDim_le_natCast_iff _ n).mp
      ((weakGlobalDim_le_globalDimension _).trans hT) _)
  have hu := hasFlatDimensionLT_restrictScalars (numeratorRingHom (S := U)) hflatU
    (n + 1) (ModuleCat.of (OreLocalization U R) (OreLocalization U M))
    ((weakGlobalDim_le_natCast_iff _ n).mp
      ((weakGlobalDim_le_globalDimension _).trans hU) _)
  exact hasProjectiveDimensionLT_of_injective_into n i hi hR
    (hasInjectiveDimensionLT_rightDual_prod (n + 1)
      (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT _ _ ht)
      (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT _ _ hu))

end DartLean
