module

public import DartLean.Slop.Dimension.GlobalDimension

@[expose] public section

/-! # Weak global dimension `≤ 1` for locally valuation-domain rings

A commutative ring all of whose localizations at maximal ideals are valuation domains has weak
global dimension at most `1` (Glaz, *Commutative Coherent Rings*, LNM 1371, Cor. 4.2.6, one
direction).  Every submodule of a flat module is flat: flatness is checked at the maximal ideals
(`Module.flat_of_localized_maximal`), where the localized submodule embeds in a flat, hence
torsion-free, module over a Bézout domain, and torsion-free modules over Bézout domains are flat
(`Module.Flat.flat_iff_torsion_eq_bot_of_isBezout`). -/

namespace DartLean

open CategoryTheory Limits

universe u

variable {R : Type u} [CommRing R]

/-- Over a ring whose localizations at maximal ideals are valuation domains, a module embedding in
a flat module is flat. -/
theorem flat_of_injective_of_localization_valuation
    (hdom : ∀ (P : Ideal R) [P.IsMaximal], IsDomain (Localization.AtPrime P))
    (htot : ∀ (P : Ideal R) [P.IsMaximal] (I J : Ideal (Localization.AtPrime P)), I ≤ J ∨ J ≤ I)
    {K F : Type u} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F] [Module.Flat R F]
    (ι : K →ₗ[R] F) (hι : Function.Injective ι) : Module.Flat R K := by
  apply Module.flat_of_localized_maximal
  intro P hP
  have := hdom P
  have : ValuationRing (Localization.AtPrime P) :=
    ValuationRing.iff_ideal_total.mpr ⟨htot P⟩
  rw [← Module.flat_iff_of_isLocalization (Localization.AtPrime P) P.primeCompl,
    Module.Flat.flat_iff_torsion_eq_bot_of_isBezout,
    ← Submodule.isTorsionFree_iff_torsion_eq_bot]
  have hF : Submodule.torsion (Localization.AtPrime P)
      (LocalizedModule P.primeCompl F) = ⊥ := Module.Flat.torsion_eq_bot
  rw [← Submodule.isTorsionFree_iff_torsion_eq_bot] at hF
  let φ := LocalizedModule.map P.primeCompl ι
  exact Function.Injective.moduleIsTorsionFree φ
    (IsLocalizedModule.map_injective P.primeCompl (LocalizedModule.mkLinearMap P.primeCompl K)
      (LocalizedModule.mkLinearMap P.primeCompl F) ι hι)
    (fun r m ↦ map_smul φ r m)

/-- **Weak global dimension `≤ 1` when every localization at a maximal ideal is a valuation
domain.**  Each module `M` is a quotient of `M →₀ R`, whose kernel is flat by
`flat_of_injective_of_localization_valuation`. -/
theorem weakGlobalDim_le_one_of_localization_valuation
    (hdom : ∀ (P : Ideal R) [P.IsMaximal], IsDomain (Localization.AtPrime P))
    (htot : ∀ (P : Ideal R) [P.IsMaximal] (I J : Ideal (Localization.AtPrime P)), I ≤ J ∨ J ≤ I) :
    weakGlobalDim R ≤ 1 := by
  have hcast : ((1 : ℕ) : WithBot ℕ∞) = 1 := by norm_num
  rw [← hcast, weakGlobalDim_le_natCast_iff]
  intro M
  refine ⟨ModuleCat.of R (M →₀ R),
    ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)), isFlat_finsupp _, ?_, ?_⟩
  · rw [ModuleCat.epi_iff_surjective]
    exact Finsupp.linearCombination_id_surjective R M
  · rw [hasFlatDimensionLT_one_iff]
    exact flat_of_injective_of_localization_valuation hdom htot
      (kernel.ι (ModuleCat.ofHom (Finsupp.linearCombination R (id : M → M)))).hom
      ((ModuleCat.mono_iff_injective _).mp inferInstance)

end DartLean
