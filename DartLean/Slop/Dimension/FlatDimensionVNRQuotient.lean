module

public import DartLean.Slop.Dimension.WeakGlobalDimFGIdeals

@[expose] public section

/-!
# Flat dimension: short exact sequences, direct sums, and modules over a regular quotient

* `hasFlatDimensionLT_middle`: in `0 → X → P → Z → 0`, `fd X, fd Z < n + 1` give `fd P < n + 1`.
* `hasFlatDimensionLT_quotient`: `fd I < n` gives `fd (R ⧸ I) < n + 1`.
* `hasFlatDimensionLT_finsupp`: `fd M < n` gives `fd (ι →₀ M) < n` (free sums of a flat
  resolution).
* `hasFlatDimensionLT_of_rightDual_retract`: if the character module `X⁺` is a retract of `Y⁺`, then
  `fd Y < n + 1` gives `fd X < n + 1` (injective dimension of `X⁺`, `Retract.hasInjectiveDimensionLT`).
* `hasFlatDimensionLT_of_vonNeumannRegular_quotient`: **if `R ⧸ I` is von Neumann regular and `X`
  is killed by `I`, then `fd_R X ≤ fd_R (R ⧸ I)`.**  `X` is a flat `R ⧸ I`-module, so `X⁺` is an
  injective `R ⧸ I`-module, hence a retract of `(⊕_X R ⧸ I)⁺` along the dual of the canonical
  surjection.  This replaces the `Tor` change-of-rings identity
  `Tor^R_n(X, N) = X ⊗_{R/I} Tor^R_n(R/I, N)`.
-/

universe u

open CategoryTheory

namespace DartLean

namespace FlatDimVNR

section Ring

variable {R : Type u} [Ring R]

/-- **Flat dimension of the middle term**: if `0 → X → P → Z → 0` is exact and `fd X, fd Z < n + 1`
then `fd P < n + 1`. -/
theorem hasFlatDimensionLT_middle {X P Z : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup P] [Module R P] [AddCommGroup Z] [Module R Z]
    (i : X →ₗ[R] P) (p : P →ₗ[R] Z) (hi : Function.Injective i) (hex : Function.Exact i p)
    (hp : Function.Surjective p) (n : ℕ) (hX : HasFlatDimensionLT (n + 1) (ModuleCat.of R X))
    (hZ : HasFlatDimensionLT (n + 1) (ModuleCat.of R Z)) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of R P) := by
  have hS := dualShortComplex_shortExact i p (fun x ↦ hex.apply_apply_eq_zero x) hi hex hp
  have h1 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hZ
  have h3 := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hX
  have h2 : HasInjectiveDimensionLT (ModuleCat.of Rᵐᵒᵖ (RightDual R P)) (n + 1) :=
    hS.hasInjectiveDimensionLT_X₂ (n + 1) h1 h3
  exact WeakGlobalDimFG.hasFlatDimensionLT_of_ext n _ fun _ _ e ↦
    e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

/-- **Retracts of character modules**: if `X⁺` is a retract of `Y⁺` (as right modules) and
`fd Y < n + 1`, then `fd X < n + 1`. -/
theorem hasFlatDimensionLT_of_rightDual_retract {X Y : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (i : RightDual R X →ₗ[Rᵐᵒᵖ] RightDual R Y)
    (r : RightDual R Y →ₗ[Rᵐᵒᵖ] RightDual R X) (h : ∀ χ, r (i χ) = χ) (n : ℕ)
    (hY : HasFlatDimensionLT (n + 1) (ModuleCat.of R Y)) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of R X) := by
  have hY' := hasInjectiveDimensionLT_rightDual_of_hasFlatDimensionLT (n + 1) _ hY
  let ret : Retract (ModuleCat.of Rᵐᵒᵖ (RightDual R X)) (ModuleCat.of Rᵐᵒᵖ (RightDual R Y)) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, by ext χ; exact h χ⟩
  have := ret.hasInjectiveDimensionLT (n + 1)
  exact WeakGlobalDimFG.hasFlatDimensionLT_of_ext n _ fun _ _ e ↦
    e.eq_zero_of_hasInjectiveDimensionLT (n + 1) le_rfl

end Ring

section CommRing

variable {R : Type u} [CommRing R]

/-- `fd I < n` gives `fd (R ⧸ I) < n + 1`. -/
theorem hasFlatDimensionLT_quotient (I : Ideal R) (n : ℕ)
    (hI : HasFlatDimensionLT n (ModuleCat.of R I)) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of R (R ⧸ I)) := by
  refine (hasFlatDimensionLT_succ_iff_ker n _).mpr ⟨ModuleCat.of R R, ModuleCat.ofHom I.mkQ,
    (isFlat_iff_flat R).mpr inferInstance, I.mkQ_surjective, ?_⟩
  exact hasFlatDimensionLT_of_iso n
    (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ I).symm).toModuleIso hI

/-- **Direct sums**: `fd M < n` gives `fd (ι →₀ M) < n`. -/
theorem hasFlatDimensionLT_finsupp (ι : Type u) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M], HasFlatDimensionLT n (ModuleCat.of R M) →
      HasFlatDimensionLT n (ModuleCat.of R (ι →₀ M)) := by
  classical
  induction n with
  | zero =>
    intro M _ _ h
    have : Subsingleton M := ModuleCat.isZero_iff_subsingleton.mp h
    exact ModuleCat.isZero_iff_subsingleton.mpr inferInstance
  | succ n ih =>
    intro M _ _ h
    obtain ⟨F, f, hF, hf, hk⟩ := (hasFlatDimensionLT_succ_iff_ker n _).mp h
    have hk' := ih (LinearMap.ker f.hom) hk
    let g : (ι →₀ F) →ₗ[R] (ι →₀ M) := Finsupp.mapRange.linearMap f.hom
    let φ : (ι →₀ LinearMap.ker f.hom) →ₗ[R] (ι →₀ F) :=
      Finsupp.mapRange.linearMap (LinearMap.ker f.hom).subtype
    have hφ : Function.Injective φ :=
      Finsupp.mapRange_injective _ (map_zero _) Subtype.coe_injective
    have hrange : LinearMap.range φ = LinearMap.ker g := by
      rw [Finsupp.ker_mapRange, Finsupp.range_mapRange_linearMap _ (Submodule.ker_subtype _),
        Submodule.range_subtype]
    refine (hasFlatDimensionLT_succ_iff_ker n _).mpr ⟨ModuleCat.of R (ι →₀ F),
      ModuleCat.ofHom g, ?_, Finsupp.mapRange_surjective _ (map_zero _) hf, ?_⟩
    · have : Module.Flat R F := (isFlat_iff_flat F).mp hF
      let e : (ι →₀ F) ≃ₗ[R] Π₀ _ : ι, F := finsuppLequivDFinsupp R
      have : Module.Flat R (ι →₀ F) := Module.Flat.of_linearEquiv e
      have h' : IsFlat R (ι →₀ F) := (isFlat_iff_flat (R := R) (ι →₀ F)).mpr this
      exact @h'
    · exact hasFlatDimensionLT_of_iso n
        ((LinearEquiv.ofInjective φ hφ).trans (LinearEquiv.ofEq _ _ hrange)).toModuleIso hk'

/-- A character of `M`, as an element of Mathlib's `CharacterModule M`. -/
def toCharacter {M : Type u} [AddCommGroup M] [Module R M] (χ : RightDual R M) :
    CharacterModule M :=
  RightDual.toHom χ

theorem toCharacter_add {M : Type u} [AddCommGroup M] [Module R M] (χ ψ : RightDual R M) :
    toCharacter (χ + ψ) = toCharacter χ + toCharacter ψ := rfl

/-- **Modules over a von Neumann regular quotient**: if `R ⧸ I` is von Neumann regular and the
`R`-module `X` is killed by `I`, then `fd (R ⧸ I) < n + 1` gives `fd X < n + 1`. -/
theorem hasFlatDimensionLT_of_vonNeumannRegular_quotient (I : Ideal R)
    (hC : IsVonNeumannRegular (R ⧸ I)) (X : Type u) [AddCommGroup X] [Module R X]
    (hX : ∀ a ∈ I, ∀ x : X, a • x = 0) (n : ℕ)
    (hIn : HasFlatDimensionLT (n + 1) (ModuleCat.of R (R ⧸ I))) :
    HasFlatDimensionLT (n + 1) (ModuleCat.of R X) := by
  classical
  have hT : Module.IsTorsionBySet R X I := fun x a ↦ hX a.val a.property x
  let : Module (R ⧸ I) X := hT.module
  have : IsScalarTower R (R ⧸ I) X := hT.isScalarTower
  have hflat : Module.Flat (R ⧸ I) X := (isFlat_iff_flat X).mp (flat_of_vonNeumannRegular hC X)
  have hinj : Module.Injective (R ⧸ I) (CharacterModule X) :=
    Module.Flat.iff_characterModule_injective.mp hflat
  let π : (X →₀ R ⧸ I) →ₗ[R ⧸ I] X := Finsupp.linearCombination (R ⧸ I) id
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective _ X
  obtain ⟨ρ, hρ⟩ := hinj.out (CharacterModule.dual π)
    (CharacterModule.dual_injective_of_surjective π hπ) LinearMap.id
  let i : RightDual R X →ₗ[Rᵐᵒᵖ] RightDual R (X →₀ R ⧸ I) :=
    RightDual.dualMap (π.restrictScalars R)
  let r : RightDual R (X →₀ R ⧸ I) →ₗ[Rᵐᵒᵖ] RightDual R X :=
    { toFun := fun χ ↦ RightDual.ofHom (ρ (toCharacter χ))
      map_add' := fun χ ψ ↦ by
        ext x
        change ρ (toCharacter (χ + ψ)) x = ρ (toCharacter χ) x + ρ (toCharacter ψ) x
        rw [toCharacter_add, map_add]
        rfl
      map_smul' := fun a χ ↦ by
        ext x
        have key : toCharacter (a • χ) = (Ideal.Quotient.mk I a.unop) • toCharacter χ := by
          ext y
          change χ (a.unop • y) = χ ((Ideal.Quotient.mk I a.unop) • y)
          rw [← algebraMap_smul (R ⧸ I) a.unop y]
          rfl
        change ρ (toCharacter (a • χ)) x = ρ (toCharacter χ) (a.unop • x)
        rw [key, map_smul, ← algebraMap_smul (R ⧸ I) a.unop x]
        rfl }
  refine hasFlatDimensionLT_of_rightDual_retract i r (fun χ ↦ ?_) n
    (hasFlatDimensionLT_finsupp X (n + 1) (R ⧸ I) hIn)
  ext x
  exact congrArg (fun φ : CharacterModule X ↦ φ x) (hρ (toCharacter χ))

end CommRing

end FlatDimVNR

end DartLean
