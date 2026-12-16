module

public import Mathlib.CategoryTheory.Abelian.Injective.Dimension
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.CategoryTheory.Abelian.RightDerived

@[expose] public section

/-! # Injective dimension after applying a left exact functor

If a left exact functor sends injectives to injectives and its derived functors on an
object are concentrated in degree two, the degree-two value has injective dimension
at most that of the original object minus two.
-/

namespace CategoryTheory

open Limits

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [EnoughInjectives C] [HasInjectiveResolutions C]

private noncomputable def cokernelRetract {X Y : D} (f : X ⟶ Y)
    [Mono f] [Injective X] : Retract (cokernel f) Y := by
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel f }
  exact ⟨hS.splittingOfInjective.s, cokernel.π f, hS.splittingOfInjective.s_g⟩

namespace Functor

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G]
  (hI : ∀ I : C, Injective I → Injective (G.obj I))

include hI in
private theorem hasInjectiveDimensionLE_obj_of_isZero_rightDerived {X : C} {n : ℕ}
    (hX : HasInjectiveDimensionLE X n)
    (hzero : ∀ j : ℕ, IsZero ((G.rightDerived (j + 1)).obj X)) :
    HasInjectiveDimensionLE (G.obj X) n := by
  induction n generalizing X with
  | zero =>
    exact (injective_iff_hasInjectiveDimensionLE_zero _).mp
      (hI X ((injective_iff_hasInjectiveDimensionLE_zero X).mpr hX))
  | succ n ih =>
    let p := (EnoughInjectives.presentation X).some
    let S := p.shortComplex
    have hS := p.shortExact_shortComplex
    have hQ : HasInjectiveDimensionLE S.X₃ n :=
      (hS.hasInjectiveDimensionLT_X₃_iff n p.injective).mpr hX
    have hGQ := ih hQ fun j ↦
      (G.isZero_rightDerived_obj_X₃_iff hS j).mpr (hzero (j + 1))
    have hmap := (G.shortExact_map_iff_isZero_rightDerived_one hS).mpr (hzero 0)
    have : HasInjectiveDimensionLT (G.obj S.X₂) 1 :=
      injective_iff_hasInjectiveDimensionLT_one.mp (hI _ p.injective)
    have hInj : HasInjectiveDimensionLT (G.obj S.X₂) (n + 2) :=
      hasInjectiveDimensionLT_of_ge _ 1 _ (by omega)
    exact hmap.hasInjectiveDimensionLT_X₁ (n + 1) hGQ hInj

include hI in
/-- For a left exact functor preserving injectives, an object with injective dimension
at most `n + 2` and derived functors concentrated in degree two has its degree-two
value of injective dimension at most `n`. -/
theorem hasInjectiveDimensionLE_rightDerived_two {X : C} {n : ℕ}
    (hX : HasInjectiveDimensionLE X (n + 2))
    (h₀ : IsZero (G.obj X)) (h₁ : IsZero ((G.rightDerived 1).obj X))
    (hhigh : ∀ j : ℕ, IsZero ((G.rightDerived (j + 3)).obj X)) :
    HasInjectiveDimensionLE ((G.rightDerived 2).obj X) n := by
  let p := (EnoughInjectives.presentation X).some
  let S := p.shortComplex
  have hS := p.shortExact_shortComplex
  have hmap := (G.shortExact_map_iff_isZero_rightDerived_one hS).mpr h₁
  have : Mono (G.map S.g) := hmap.exact.mono_g (h₀.eq_of_src _ _)
  have : Epi (G.map S.g) := hmap.epi_g
  have : IsIso (G.map S.g) := isIso_of_mono_of_epi _
  have : Injective (G.obj S.X₂) := hI _ p.injective
  have hQ : Injective (G.obj S.X₃) := (Retract.ofIso (asIso (G.map S.g)).symm).injective
  let q := (EnoughInjectives.presentation S.X₃).some
  let T := q.shortComplex
  have hT := q.shortExact_shortComplex
  have hQdim : HasInjectiveDimensionLE S.X₃ (n + 1) :=
    (hS.hasInjectiveDimensionLT_X₃_iff (n + 1) p.injective).mpr (by simpa [Nat.add_assoc] using hX)
  have hTdim : HasInjectiveDimensionLE T.X₃ n :=
    (hT.hasInjectiveDimensionLT_X₃_iff n q.injective).mpr hQdim
  have hGT := G.hasInjectiveDimensionLE_obj_of_isZero_rightDerived hI hTdim fun j ↦
    (G.isZero_rightDerived_obj_X₃_iff hT j).mpr
      ((G.isZero_rightDerived_obj_X₃_iff hS (j + 1)).mpr (hhigh j))
  let U := T.map G
  have hU : U.Exact := hT.exact.map_of_mono_of_preservesKernel G hT.mono_f inferInstance
  let j := cokernel.desc U.f U.g U.zero
  have : Mono j := hU.mono_cokernelDesc
  have : Injective U.X₁ := hQ
  have : Injective U.X₂ := hI _ q.injective
  have : Mono U.f := inferInstanceAs (Mono (G.map T.f))
  have : Injective (cokernel U.f) := (cokernelRetract U.f).injective
  let e : (G.rightDerived 2).obj X ≅ cokernel j :=
    G.rightDerivedObjX₁IsoOfShortExact hS 0 ≪≫
      G.rightDerivedOneIsoCokernel hT ≪≫
      cokernelIsoOfEq (cokernel.π_desc U.f U.g U.zero).symm ≪≫
      cokernelEpiComp j (cokernel.π U.f)
  have : HasInjectiveDimensionLT U.X₃ (n + 1) := hGT
  exact ((Retract.ofIso e).trans (cokernelRetract j)).hasInjectiveDimensionLT (n + 1)

end Functor

namespace ModuleTensorHom

open TensorProduct
open scoped ModuleCat.Algebra

universe u

variable {B A : Type u} [CommRing B] [Ring A] [Algebra B A] (M : ModuleCat.{u} A)

/-- Tensor over the central scalar ring, keeping the action on the left tensor factor. -/
noncomputable def tensor : ModuleCat.{u} B ⥤ ModuleCat.{u} A where
  obj N := ModuleCat.of A (M ⊗[B] N)
  map f := ModuleCat.ofHom (AlgebraTensorModule.map LinearMap.id f.hom)
  map_id N := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x y ↦ by
    change AlgebraTensorModule.map (LinearMap.id : M →ₗ[A] M)
      (LinearMap.id : N →ₗ[B] N) (x ⊗ₜ[B] y) = x ⊗ₜ[B] y
    rw [AlgebraTensorModule.map_tmul]; rfl
  map_comp f g := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x y ↦ by
    change AlgebraTensorModule.map (LinearMap.id : M →ₗ[A] M) (g.hom.comp f.hom)
      (x ⊗ₜ[B] y) = AlgebraTensorModule.map (LinearMap.id : M →ₗ[A] M) g.hom
        (AlgebraTensorModule.map (LinearMap.id : M →ₗ[A] M) f.hom (x ⊗ₜ[B] y))
    rw [AlgebraTensorModule.map_tmul, LinearMap.comp_apply, AlgebraTensorModule.map_tmul,
      AlgebraTensorModule.map_tmul]
    rfl

/-- Currying identifies maps from the tensor product with maps into the linear Hom module. -/
noncomputable def homEquiv (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (P : ModuleCat.{u} A) :
    ((tensor M).obj N ⟶ P) ≃ (N ⟶ ModuleCat.of B (M ⟶ P)) where
  toFun f :=
    let f' : M ⊗[B] N →ₗ[A] P := f.hom
    ModuleCat.ofHom
    { toFun := fun y ↦ ModuleCat.ofHom
        { toFun := fun x ↦ f' (x ⊗ₜ[B] y)
          map_add' x x' := by rw [add_tmul, map_add]
          map_smul' a x := by rw [← smul_tmul', map_smul]; rfl }
      map_add' y y' := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change f' (x ⊗ₜ[B] (y + y')) = f' (x ⊗ₜ[B] y) + f' (x ⊗ₜ[B] y')
        rw [tmul_add, map_add]
      map_smul' b y := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
        change f' (x ⊗ₜ[B] (b • y)) = b • f' (x ⊗ₜ[B] y)
        rw [tmul_smul, f'.map_smul_of_tower] }
  invFun g :=
    let g' : N →ₗ[B] (M ⟶ P) := g.hom
    ModuleCat.ofHom <| AlgebraTensorModule.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ g' y x
          map_add' y y' := by
            rw [map_add]
            rfl
          map_smul' b y := by
            rw [map_smul]
            rfl }
      map_add' x x' := LinearMap.ext fun y ↦ by
        exact (g' y).hom.map_add _ _
      map_smul' a x := LinearMap.ext fun y ↦ by
        exact (g' y).hom.map_smul _ _ }
  left_inv f := ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x y ↦ by
    simp [tensor]
  right_inv g := ModuleCat.hom_ext <| LinearMap.ext fun y ↦
    ModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
      simp [tensor]

private theorem homEquiv_symm_tmul (M : ModuleCat.{u} A) (N : ModuleCat.{u} B)
    (P : ModuleCat.{u} A) (g : N ⟶ ModuleCat.of B (M ⟶ P)) (x : M) (y : N) :
    ((homEquiv M N P).symm g).hom (x ⊗ₜ[B] y) = (g.hom y : M ⟶ P) x := by
  change AlgebraTensorModule.lift _ (x ⊗ₜ[B] y) = _
  simp

/-- The (B)-valued Hom functor on (A)-modules is right adjoint to tensoring over (B). -/
noncomputable def adjunction (M : ModuleCat.{u} A) :
    (tensor M : ModuleCat.{u} B ⥤ ModuleCat.{u} A) ⊣
      (linearCoyoneda B (ModuleCat A)).obj (Opposite.op M) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv M
      homEquiv_naturality_left_symm f g :=
        ModuleCat.hom_ext <| AlgebraTensorModule.ext fun x y ↦ by
          change ((homEquiv M _ _).symm (f ≫ g)).hom (x ⊗ₜ[B] y) =
            ((homEquiv M _ _).symm g).hom
              (AlgebraTensorModule.map (LinearMap.id : M →ₗ[A] M) f.hom (x ⊗ₜ[B] y))
          rw [AlgebraTensorModule.map_tmul, LinearMap.id_apply, homEquiv_symm_tmul,
            homEquiv_symm_tmul]
          rfl
      homEquiv_naturality_right f g :=
        ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ModuleCat.hom_ext <| LinearMap.ext fun x ↦ rfl }

/-- When the tensor factor is flat over (B), its Hom functor sends injectives to injectives. -/
theorem injective_obj (M : ModuleCat.{u} A) [Module.Flat B M]
    (I : ModuleCat.{u} A) (hI : Injective I) :
    Injective (((linearCoyoneda B (ModuleCat A)).obj (Opposite.op M)).obj I) := by
  let F : ModuleCat.{u} B ⥤ ModuleCat.{u} A := tensor M
  have : F.PreservesMonomorphisms := ⟨fun f hf ↦
    (ModuleCat.mono_iff_injective _).mpr
      (Module.Flat.lTensor_preserves_injective_linearMap (M := M) f.hom
        ((ModuleCat.mono_iff_injective _).mp hf))⟩
  exact (adjunction M).map_injective I hI

end ModuleTensorHom

end CategoryTheory
