module

public import DartLean.Slop.Dimension.WeakGlobalDimFGIdeals

@[expose] public section

/-!
# Infinite flat dimension from a chain of two-step flat resolutions (any ring)

A noncommutative, two-step form of `BadRelation.BadChain`: let `P` be a class of left
`A`-modules, none of them flat, such that every member `M` has a two-step flat resolution
`0 → K → F₂ → F₁ → M → 0` (`F₁`, `F₂` flat) whose second syzygy `K` is again in `P`.  Then every
member has infinite flat dimension, so `weakGlobalDim A = ⊤`.

Dualizing to character modules (`RightDual`), `id M⁺ < n + 2` forces `id K⁺ < n + 1`; since no
`M⁺` is injective (Lambek's converse `isFlat_of_baer_fg`), no `M⁺` has finite injective dimension.
-/

universe u

open CategoryTheory

namespace DartLean

namespace TwoStepFlatChain

variable {A : Type u} [Ring A]

theorem not_injective_rightDual {M : Type u} [AddCommGroup M] [Module A M] (hM : ¬ IsFlat A M) :
    ¬ Module.Injective Aᵐᵒᵖ (RightDual A M) := fun hinj ↦
  hM (WeakGlobalDimFG.isFlat_of_baer_fg fun I _ g ↦ Module.Baer.of_injective hinj I g)

theorem rightDual_hasInjectiveDimensionLT_of_isFlat (n : ℕ) {F : Type u} [AddCommGroup F]
    [Module A F] (hF : IsFlat A F) :
    HasInjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (RightDual A F)) (n + 1) := by
  have : Module.Injective Aᵐᵒᵖ (RightDual A F) := (baer_rightDual_of_isFlat hF).injective
  have := Module.injective_object_of_injective_module Aᵐᵒᵖ (RightDual A F)
  have := injective_iff_hasInjectiveDimensionLT_one.mp this
  exact hasInjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega)

/-- Dimension shift along `0 → K → F → M → 0` with `F` flat: `id M⁺ < n + 2 → id K⁺ < n + 1`. -/
theorem shift {K F M : Type u} [AddCommGroup K] [Module A K] [AddCommGroup F] [Module A F]
    [AddCommGroup M] [Module A M] (hF : IsFlat A F) (i : K →ₗ[A] F) (p : F →ₗ[A] M)
    (hi : Function.Injective i) (hex : Function.Exact i p) (hp : Function.Surjective p) (n : ℕ)
    (h : HasInjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (RightDual A M)) (n + 2)) :
    HasInjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (RightDual A K)) (n + 1) :=
  (dualShortComplex_shortExact i p (fun k ↦ hex.apply_apply_eq_zero k) hi hex hp
    ).hasInjectiveDimensionLT_X₃ (n + 1) (rightDual_hasInjectiveDimensionLT_of_isFlat n hF) h

/-- The hypotheses: no member of `P` is flat, and every member has a two-step flat resolution
`0 → K → F₂ → F₁ → M → 0` with `K ∈ P`. -/
structure Chain (P : ModuleCat.{u} A → Prop) : Prop where
  not_flat : ∀ M, P M → ¬ IsFlat A M
  step : ∀ M, P M → ∃ (K F₂ F₁ : ModuleCat.{u} A) (i : K →ₗ[A] F₂) (p₂ : F₂ →ₗ[A] F₁)
    (p₁ : F₁ →ₗ[A] M), IsFlat A F₂ ∧ IsFlat A F₁ ∧ Function.Injective i ∧
    Function.Exact i p₂ ∧ Function.Exact p₂ p₁ ∧ Function.Surjective p₁ ∧ P K

theorem Chain.not_hasInjectiveDimensionLT {P : ModuleCat.{u} A → Prop} (hP : Chain P) (n : ℕ) :
    ∀ M, P M → ¬ HasInjectiveDimensionLT (ModuleCat.of Aᵐᵒᵖ (RightDual A M)) (n + 1) := by
  induction n with
  | zero =>
    intro M hM h
    have : Injective (ModuleCat.of Aᵐᵒᵖ (RightDual A M)) :=
      injective_iff_hasInjectiveDimensionLT_one.mpr h
    exact not_injective_rightDual (hP.not_flat M hM)
      (Module.injective_module_of_injective_object _ _)
  | succ n ih =>
    intro M hM h
    obtain ⟨K, F₂, F₁, i, p₂, p₁, hF₂, hF₁, hi, hex₂, hex₁, hp₁, hK⟩ := hP.step M hM
    -- `0 → ker p₁ → F₁ → M → 0`
    have h₁ := shift hF₁ (LinearMap.ker p₁).subtype p₁ (Submodule.injective_subtype _)
      (LinearMap.exact_subtype_ker_map p₁) hp₁ n h
    -- `0 → K → F₂ → ker p₁ → 0`
    let q : F₂ →ₗ[A] LinearMap.ker p₁ :=
      p₂.codRestrict _ fun x ↦ LinearMap.mem_ker.mpr (hex₁.apply_apply_eq_zero x)
    have hq : Function.Surjective q := by
      rintro ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := (hex₁ y).mp (LinearMap.mem_ker.mp hy)
      exact ⟨x, rfl⟩
    have hexq : Function.Exact i q := fun x ↦ by
      rw [← hex₂ x]
      exact ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩
    have := h₁
    exact ih K hK (shift hF₂ i q hi hexq hq n
      (hasInjectiveDimensionLT_of_ge _ (n + 1) (n + 2) (by omega)))

theorem Chain.not_hasFlatDimensionLT {P : ModuleCat.{u} A → Prop} (hP : Chain P)
    {M : ModuleCat.{u} A} (hM : P M) (n : ℕ) : ¬ HasFlatDimensionLT n M := fun h ↦
  hP.not_hasInjectiveDimensionLT n M hM
    (hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _
      (hasFlatDimensionLT_succ n _ h))

/-- **A two-step chain forces infinite weak global dimension.** -/
theorem Chain.weakGlobalDim_eq_top {P : ModuleCat.{u} A → Prop} (hP : Chain P)
    {M : ModuleCat.{u} A} (hM : P M) : weakGlobalDim A = ⊤ := by
  have h : ∀ n : ℕ, ¬ flatDimension M < n := fun n hlt ↦
    hP.not_hasFlatDimensionLT hM n (flatDimension_lt_iff.mp hlt)
  have hfd : flatDimension M = ⊤ := by
    rcases hfd : flatDimension M with _ | k
    · exact absurd (by rw [hfd]; exact WithBot.bot_lt_coe _) (h 0)
    · induction k with
      | top => rfl
      | coe k =>
        refine absurd ?_ (h (k + 1))
        rw [hfd]
        exact WithBot.coe_lt_coe.mpr (by exact_mod_cast Nat.lt_succ_self k)
  exact top_le_iff.mp (hfd.symm.le.trans
    (le_iSup (fun N : ModuleCat.{u} A ↦ flatDimension N) _))

end TwoStepFlatChain

end DartLean
