module

public import DartLean.Slop.Rings.R_196.WGDBase
public import DartLean.Slop.FreeAlgebra.FreeAlgebraGlobalDim
public import Mathlib.LinearAlgebra.FreeAlgebra
public import DartLean.Slop.Rings.R_196.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Pi

@[expose] public section

/-! # `R_196` weak global dimension: the standard resolution over `A8`

For a left `A8`-module `U` (any universe) the rational complex
`0 → (Fin 8 → A8 ⊗ U) →ᵈ A8 ⊗ U →ᵋ U → 0`, `d(eᵢ ⊗ a ⊗ u) = a xᵢ ⊗ u − a ⊗ xᵢ u`,
`ε(a ⊗ u) = a u`, is exact (`dF_injective`, `exact_dF_εF`).

This is the standard resolution of `FreeAlgebraGlobalDim` (`d_injective`, `exact_d_ε`),
transported along the monomial basis `A8 ⊗ N ≃ (FreeMonoid (Fin 8) →₀ N)`, `w ⊗ n ↦ w ⊗ n`.
-/

namespace DartLean.R_196.WGD

open FreeField R196 TensorProduct FreeAlgebraGlobalDim

variable (U : Type*) [AddCommGroup U] [Module ℚ U]

/-- `Fin 8 → A8 ⊗ U`, the rational model of `F ⊗ E ⊗ U`. -/
abbrev TF := Fin 8 → A8 ⊗[ℚ] U

open scoped Classical in
/-- The monomial basis: `Q N = FreeMonoid (Fin 8) →₀ N ≃ A8 ⊗ N`. -/
noncomputable def E0 : Q (Fin 8) U ≃ₗ[ℚ] A8 ⊗[ℚ] U :=
  (equivFinsuppOfBasisLeft (FreeAlgebra.basisFreeMonoid ℚ (Fin 8))).symm

/-- `Q (Fin 8 →₀ U) ≃ TF U`. -/
noncomputable def E1 : Q (Fin 8) (Fin 8 →₀ U) ≃ₗ[ℚ] TF U :=
  E0 (Fin 8 →₀ U) ≪≫ₗ TensorProduct.congr (LinearEquiv.refl ℚ A8)
    (Finsupp.linearEquivFunOnFinite ℚ U (Fin 8)) ≪≫ₗ piRight ℚ ℚ A8 fun _ => U

variable {U}

theorem E0_sg (w : FreeMonoid (Fin 8)) (u : U) : E0 U (sg w u) = wd ℚ w ⊗ₜ u := by
  have hb : FreeAlgebra.basisFreeMonoid ℚ (Fin 8) w = wd ℚ w := by
    simp [FreeAlgebra.basisFreeMonoid, FreeAlgebra.equivMonoidAlgebraFreeMonoid, wd]
  classical
  refine (equivFinsuppOfBasisLeft_symm_apply _ (Finsupp.single w u)).trans ?_
  rw [Finsupp.sum_single_index (by rw [tmul_zero]), hb]

theorem E1_sg (w : FreeMonoid (Fin 8)) (i : Fin 8) (u : U) :
    E1 U (sg w (Finsupp.single i u)) = Pi.single i (wd ℚ w ⊗ₜ u) := by
  ext j
  simp [E1, E0_sg, tmul_single]

variable [Module A8 U] [IsScalarTower ℚ A8 U]

/-- The action of `a ∈ A8` on `U`, as a `ℚ`-linear map. -/
noncomputable def actU (a : A8) : U →ₗ[ℚ] U where
  toFun u := a • u
  map_add' := smul_add a
  map_smul' q u := by
    simp only [RingHom.id_apply]
    rw [← algebraMap_smul A8 q u, ← algebraMap_smul A8 q (a • u), smul_smul, smul_smul,
      Algebra.commutes]

@[simp] theorem actU_apply (a : A8) (u : U) : actU a u = a • u := rfl

variable (U) in
/-- The differential `d(eᵢ ⊗ a ⊗ u) = a xᵢ ⊗ u − a ⊗ xᵢ u`. -/
noncomputable def dF : TF U →ₗ[ℚ] A8 ⊗[ℚ] U :=
  dd (fun i => LinearMap.mulRight ℚ (gen i)) (fun i => actU (gen i))

theorem dF_single (i : Fin 8) (a : A8) (u : U) :
    dF U (Pi.single i (a ⊗ₜ u)) = (a * gen i) ⊗ₜ u - a ⊗ₜ (gen i • u) := by
  rw [dF, dd_single_tmul]; rfl

variable (U) in
/-- The augmentation `ε(a ⊗ u) = a u`. -/
noncomputable def εF : A8 ⊗[ℚ] U →ₗ[ℚ] U :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (a : A8) (u : U) => a • u) add_smul
    (fun q a u => by rw [smul_assoc]) smul_add (fun q a u => by rw [smul_comm]))

@[simp] theorem εF_tmul (a : A8) (u : U) : εF U (a ⊗ₜ u) = a • u := rfl

theorem dF_E1 (q : Q (Fin 8) (Fin 8 →₀ U)) : dF U (E1 U q) = E0 U (d ℚ (Fin 8) U q) := by
  induction q using Q2_induction with
  | h0 => simp
  | hadd p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | hsg w i u => rw [E1_sg, dF_single, d_sg, map_sub, E0_sg, E0_sg, map_mul, wd_of]

theorem εF_E0 (q : Q (Fin 8) U) : εF U (E0 U q) = ε ℚ (Fin 8) U q := by
  induction q using Q_induction with
  | h0 => simp
  | hadd p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | hsg w u => rw [E0_sg, εF_tmul, ε_sg]

variable (U) in
theorem dF_injective : Function.Injective (dF U) := fun a b h => by
  rw [← (E1 U).apply_symm_apply a, ← (E1 U).apply_symm_apply b, dF_E1, dF_E1] at h
  simpa using d_injective ((E0 U).injective h)

variable (U) in
theorem exact_dF_εF : Function.Exact (dF U) (εF U) := fun x => by
  obtain ⟨q, rfl⟩ := (E0 U).surjective x
  rw [εF_E0, exact_d_ε]
  constructor
  · rintro ⟨p, rfl⟩; exact ⟨E1 U p, dF_E1 p⟩
  · rintro ⟨t, ht⟩
    obtain ⟨p, rfl⟩ := (E1 U).surjective t
    exact ⟨p, (E0 U).injective ((dF_E1 p).symm.trans ht)⟩

end DartLean.R_196.WGD
