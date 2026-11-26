module

public import DartLean.Slop.Rings.R_39.Dimension
public import DartLean.Slop.Triangular.DecidedLeftovers
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Dimension.OsofskyExact
public import DartLean.Slop.Dimension.BooleanIdempotentsGlobalDim
public import DartLean.Slop.Modules.CoherentRules
public import Mathlib.LinearAlgebra.TensorProduct.Projective

@[expose] public section

/-! # `DIM_000004` (left) for `RING_000039`: `l.gl.dim = alephIndex 𝔠 + 1`

Chase's ring `T = [[A, A], [0, S]]` (`S = ∏_ℕ 𝔽₂`, `A = S / I` for the ultrafilter ideal `I`) has
the same left global dimension as `S`, for every parameter.

* `≥`: the lower-right coordinate functor `M ↦ e₂M` is exact and preserves projectives, and
  inflation along `T → S` followed by it is the identity (`coeff_globalDimension_le`).
* `≤`: every left `T`-module `M` is an extension of the inflation of `e₂M` by a module inflated
  from `A` (projective, `A` being a field).  Inflations `(0, Y)` have `pd ≤ max(1, pd_S Y)`:
  inducing through the projective second column `Te₂ = A ⊕ S` (flat over the regular ring `S`)
  gives `0 → (A ⊗_S Y, 0) → Te₂ ⊗_S Y → (0, Y) → 0` (`globalDimension_le_of_coeff`).

Since `l.gl.dim S ≥ 2`, `l.gl.dim T = l.gl.dim S = alephIndex 𝔠 + 1` (B. L. Osofsky, *Homological
dimension and cardinality*, Trans. Amer. Math. Soc. 151 (1970) 641–649, §3.3:
`globalDimension_pi_eq`).  Compare S. U. Chase, *A generalization of the ring of triangular
matrices*, Nagoya Math. J. 18 (1961) 13–25, Prop. 3.1.
-/

open CategoryTheory ModuleCat TensorProduct
open scoped TensorProduct
namespace DartLean

/-- Tensoring with a bimodule flat over the base and projective over the target
ring preserves finite upper bounds on projective dimension. -/
theorem hasProjectiveDimensionLT_tensor_of_flat_projective {S T P : Type u} [CommRing S] [Ring T]
    [Algebra S T]
    [AddCommGroup P] [Module S P] [Module T P] [IsScalarTower S T P]
    [Module.Flat S P] [Module.Projective T P]
    (n : ℕ) (Y : ModuleCat.{u} S)
    (h : HasProjectiveDimensionLT Y (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of T (P ⊗[S] Y)) (n + 1) := by
  induction n generalizing Y with
  | zero =>
    have hP : Projective Y := projective_iff_hasProjectiveDimensionLT_one.mpr h
    have : Module.Projective S Y := (IsProjective.iff_projective (R := S) Y).mpr hP
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      ((IsProjective.iff_projective (R := T) _).mp inferInstance)
  | succ n ih =>
    let Q := Projective.over Y
    let g := (Projective.π Y).hom
    have hg : Function.Surjective g := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have hQ : Projective Q := by dsimp [Q]; infer_instance
    have hQ1 : HasProjectiveDimensionLT Q 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hQ
    have hK : HasProjectiveDimensionLT (ModuleCat.of S (LinearMap.ker g)) (n + 1) :=
      (g.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₁ (n + 1)
        (hasProjectiveDimensionLT_of_ge Q 1 (n + 1) (by omega)) h
    let C : ShortComplex (ModuleCat.{u} T) :=
      .mk (ModuleCat.ofHom (AlgebraTensorModule.lTensor T P (LinearMap.ker g).subtype))
        (ModuleCat.ofHom (AlgebraTensorModule.lTensor T P g)) (by
          ext x y
          simp [g])
    have hC : C.ShortExact := ModuleCat.shortComplex_shortExact C
      (Module.Flat.lTensor_exact P (LinearMap.exact_subtype_ker_map g))
      (Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.ker g).subtype
        Subtype.val_injective)
      (LinearMap.lTensor_surjective P hg)
    have : Module.Projective S Q := (IsProjective.iff_projective (R := S) Q).mpr hQ
    have hP : Projective C.X₂ := (IsProjective.iff_projective (R := T) _).mp inferInstance
    have hP1 : HasProjectiveDimensionLT C.X₂ 1 := projective_iff_hasProjectiveDimensionLT_one.mp hP
    exact hC.hasProjectiveDimensionLT_X₃ (n + 1) (ih _ hK)
      (hasProjectiveDimensionLT_of_ge C.X₂ 1 (n + 2) (by omega))

namespace R_39

variable (prm : R_39.Param)
local notation "A" => A_39 prm
local notation "S" => S_39
local notation "N" => R_39N prm
local notation "T" => Triangular A S N

private noncomputable def centerHom : S →+* T :=
  (TrivSqZeroExt.inlHom (A × S) (TriBimod A S N)).comp ((res prm).prod (RingHom.id S))

private noncomputable instance : Algebra S T :=
  (centerHom prm).toAlgebra' fun s x => by
    change (TrivSqZeroExt.inl (res prm s, s) : T) * x =
      x * TrivSqZeroExt.inl (res prm s, s)
    apply TrivSqZeroExt.ext
    · simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_inl]
      exact mul_comm _ _
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inl, smul_zero, add_zero,
        zero_add, TrivSqZeroExt.fst_inl, TriBimod.smul_def, TriBimod.op_smul_def]
      rfl

private noncomputable abbrev bottomHom : T →+* S :=
  (RingHom.snd A S).comp (TriGlDim.piD A S N)

local notation "P" => TriGlDim.colTwo A S N

private theorem vnr : IsVonNeumannRegular S :=
  fun x => ⟨1, by rw [mul_one, S_39_boolean]⟩

private theorem all_A_projective (M : ModuleCat.{0} A) : Projective M := by
  let : (I_39 prm).IsMaximal := I_39_isMaximal
  let : Field A := Ideal.Quotient.field _
  have : Module.Projective A M := inferInstance
  exact (IsProjective.iff_projective (R := A) M).mp this

private theorem projective_of_top (M : ModuleCat.{0} A) :
    Projective ((restrictScalars (TriGlDim.piA A S N)).obj M) := by
  exact projective_restrictScalars TriGlDim.projective_restrictScalars_piA (all_A_projective _ M)

private noncomputable abbrev Top (M : ModuleCat.{0} A) :=
  (restrictScalars (TriGlDim.piA A S N)).obj M
private noncomputable abbrev Bot (Y : ModuleCat.{0} S) := (restrictScalars (bottomHom prm)).obj Y

private noncomputable def colBottom : P →ₗ[T] Bot prm (ModuleCat.of S S) where
  toFun x := x.val.fst.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def colTop : Top prm (ModuleCat.of A A) →ₗ[T] P where
  toFun a := ⟨TrivSqZeroExt.inr (TriBimod.of (R_39N.of a)), rfl⟩
  map_add' a b := by
    apply Subtype.ext
    exact TrivSqZeroExt.inr_add _ _ _
  map_smul' t a := by
    apply Subtype.ext
    exact (TriGlDim.mul_inr t (TriBimod.of (R_39N.of a))).symm

private theorem col_exact : Function.Exact (colTop prm) (colBottom prm) := by
  intro y
  constructor
  · intro hy
    refine ⟨R_39.entry y.val, Subtype.ext ?_⟩
    apply TrivSqZeroExt.ext
    · exact Prod.ext (show y.val.fst.1 = 0 from y.property).symm
        (show y.val.fst.2 = 0 from hy).symm
    · rfl
  · rintro ⟨a, rfl⟩
    rfl

private theorem colTop_injective : Function.Injective (colTop prm) :=
  fun _ _ h => congrArg (fun y : P => R_39.entry y.val) h

private theorem colBottom_surjective : Function.Surjective (colBottom prm) :=
  fun b => ⟨⟨TrivSqZeroExt.inl (0,b), rfl⟩, rfl⟩


private noncomputable abbrev Res (M : ModuleCat.{0} T) :=
  (restrictScalars (centerHom prm)).obj M

private noncomputable def eTwo : T := TrivSqZeroExt.inl (0, 1)

private theorem eTwo_mul (t : T) : eTwo prm * t = centerHom prm (bottomHom prm t) * eTwo prm := by
  apply TrivSqZeroExt.ext
  · change (0 * t.fst.1, 1 * t.fst.2) = (res prm t.fst.2 * 0, t.fst.2 * 1)
    simp
  · simp [eTwo, centerHom, TrivSqZeroExt.snd_mul, TriBimod.smul_def]

private theorem bottomHom_eTwo : bottomHom prm (eTwo prm) = 1 := rfl

private noncomputable def bottomProj (M : ModuleCat.{0} T) : Res prm M →ₗ[S] Res prm M where
  toFun m := (eTwo prm) • (show M from m)
  map_add' _ _ := smul_add _ _ _
  map_smul' s m := by
    change eTwo prm • ((centerHom prm s) • (show M from m)) =
      (centerHom prm s) • (eTwo prm • (show M from m))
    rw [← mul_smul, ← mul_smul]
    exact congrArg (fun t : T => t • (show M from m)) ((Algebra.commutes s (eTwo prm)).symm)

private noncomputable abbrev Bottom (M : ModuleCat.{0} T) :=
  ModuleCat.of S (LinearMap.range (bottomProj prm M))

private noncomputable def bottomMap {M M' : ModuleCat.{0} T} (f : M ⟶ M') :
    Bottom prm M ⟶ Bottom prm M' :=
  ModuleCat.ofHom
    { toFun := fun m => ⟨f (show M from m.val), by
        obtain ⟨x, hx⟩ := m.property
        refine ⟨f (show M from x), ?_⟩
        change eTwo prm • f (show M from x) = f (show M from m.val)
        rw [← f.hom.map_smul]
        exact congrArg (fun y : M => f y) hx⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun s m => Subtype.ext (f.hom.map_smul (centerHom prm s) (show M from m.val)) }

private theorem bottomProj_idem (M : ModuleCat.{0} T) (x : Res prm M) :
    bottomProj prm M (bottomProj prm M x) = bottomProj prm M x := by
  change eTwo prm • (eTwo prm • (show M from x)) = eTwo prm • (show M from x)
  rw [← mul_smul, eTwo_mul, bottomHom_eTwo, map_one, one_mul]

private theorem bottomProj_mem_fix (M : ModuleCat.{0} T) (x : Bottom prm M) :
    bottomProj prm M x.val = x.val := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy, bottomProj_idem]

private noncomputable def bottomInfl (M : ModuleCat.{0} T) :
    M ⟶ Bot prm (Bottom prm M) :=
  ModuleCat.ofHom (X := M) (Y := Bot prm (Bottom prm M))
    { toFun := fun m => ⟨bottomProj prm M m, LinearMap.mem_range_self _ (show Res prm M from m)⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun t m => by
        apply Subtype.ext
        change eTwo prm • (t • m) =
          (centerHom prm (bottomHom prm t)) • (eTwo prm • m)
        rw [← mul_smul, ← mul_smul, eTwo_mul] }

private theorem bottom_projective {M : ModuleCat.{0} T} (hM : Projective M) :
    Projective (Bottom prm M) := by
  refine ⟨?_⟩
  intro X Y f g hg
  let F := restrictScalars.{0} (bottomHom prm)
  have : Epi (F.map g) := (ModuleCat.epi_iff_surjective _).mpr
    ((ModuleCat.epi_iff_surjective g).mp hg)
  obtain ⟨h, hh⟩ := hM.factors (bottomInfl prm M ≫ F.map f) (F.map g)
  let k : Bottom prm M ⟶ X := ModuleCat.ofHom
    { toFun := fun x => h (show M from x.val)
      map_add' := fun _ _ => h.hom.map_add _ _
      map_smul' := fun s x => h.hom.map_smul (centerHom prm s) (show M from x.val) }
  refine ⟨k, ?_⟩
  ext x
  have hx := congrArg (fun f : M ⟶ F.obj Y => f (show M from x.val)) hh
  simp only [F] at hx
  change g (h (show M from x.val)) = f ⟨bottomProj prm M x.val, _⟩ at hx
  exact hx.trans (congrArg (fun a : Bottom prm M => f a) (Subtype.ext (bottomProj_mem_fix prm M x)))


private theorem bottom_shortExact {C : ShortComplex (ModuleCat.{0} T)} (hC : C.ShortExact) :
    (ShortComplex.mk (bottomMap prm C.f) (bottomMap prm C.g) (by
      ext x
      exact congrArg (fun t : C.X₁ ⟶ C.X₃ => t (show C.X₁ from x.val)) C.zero)).ShortExact := by
  have hfi := (ModuleCat.mono_iff_injective C.f).mp hC.mono_f
  have hgs := (ModuleCat.epi_iff_surjective C.g).mp hC.epi_g
  have he := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact C).mp hC.exact
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := (he (show C.X₂ from y.val)).mp (congrArg Subtype.val hy)
      refine ⟨⟨bottomProj prm C.X₁ x, LinearMap.mem_range_self _ (show Res prm C.X₁ from x)⟩,
        Subtype.ext ?_⟩
      change C.f (eTwo prm • x) = y.val
      rw [C.f.hom.map_smul, hx]
      exact bottomProj_mem_fix prm C.X₂ y
    · rintro ⟨x, rfl⟩
      apply Subtype.ext
      exact (he (C.f (show C.X₁ from x.val))).mpr ⟨x.val, rfl⟩
  · intro x y h
    exact Subtype.ext (hfi (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := hgs (show C.X₃ from y.val)
    refine ⟨⟨bottomProj prm C.X₂ x, LinearMap.mem_range_self _ (show Res prm C.X₂ from x)⟩,
      Subtype.ext ?_⟩
    change C.g (eTwo prm • x) = y.val
    rw [C.g.hom.map_smul, hx]
    exact bottomProj_mem_fix prm C.X₃ y

private theorem bottom_hasPDLT (n : ℕ) (M : ModuleCat.{0} T)
    (h : HasProjectiveDimensionLT M (n + 1)) :
    HasProjectiveDimensionLT (Bottom prm M) (n + 1) := by
  induction n generalizing M with
  | zero =>
    exact projective_iff_hasProjectiveDimensionLT_one.mp
      (bottom_projective prm (projective_iff_hasProjectiveDimensionLT_one.mpr h))
  | succ n ih =>
    let Q := Projective.over M
    let f := (Projective.π M).hom
    have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective _).mp inferInstance
    have hQ : Projective Q := by dsimp [Q]; infer_instance
    have hQ1 : HasProjectiveDimensionLT Q 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp hQ
    have hK : HasProjectiveDimensionLT (ModuleCat.of T (LinearMap.ker f)) (n + 1) :=
      (f.shortExact_shortComplexKer hf).hasProjectiveDimensionLT_X₁ (n + 1)
        (hasProjectiveDimensionLT_of_ge Q 1 (n + 1) (by omega)) h
    have hB1 : HasProjectiveDimensionLT (Bottom prm Q) 1 :=
      projective_iff_hasProjectiveDimensionLT_one.mp (bottom_projective prm hQ)
    exact (bottom_shortExact prm (f.shortExact_shortComplexKer hf)).hasProjectiveDimensionLT_X₃
      (n + 1)
      (ih _ hK) (hasProjectiveDimensionLT_of_ge (Bottom prm Q) 1 (n + 2) (by omega))

private noncomputable def bottomInflIso (Y : ModuleCat.{0} S) :
    Bottom prm (Bot prm Y) ≅ Y :=
  LinearEquiv.toModuleIso
    { toFun x := x.val
      invFun y := ⟨y, y, by change (1 : S) • y = y; simp⟩
      left_inv x := Subtype.ext rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }

private theorem coeff_globalDimension_le (n : ℕ)
    (hn : globalDimension.{0} T ≤ n) :
    globalDimension.{0} S ≤ n := by
  rw [globalDimension_le_iff] at hn ⊢
  intro Y
  have : HasProjectiveDimensionLT (Bottom prm (Bot prm Y)) (n + 1) :=
    bottom_hasPDLT prm n _ (hn (Bot prm Y))
  exact hasProjectiveDimensionLT_of_iso (bottomInflIso prm Y) (n + 1)


private noncomputable local instance : Algebra S A := (res prm).toAlgebra
local notation "TA" => Top prm (ModuleCat.of A A)
local notation "BS" => Bot prm (ModuleCat.of S S)

private noncomputable local instance : Module S TA := inferInstanceAs (Module S A)
private noncomputable local instance : Module S BS := inferInstanceAs (Module S S)

private local instance : IsScalarTower S T TA where
  smul_assoc s t a := show (res prm s * t.fst.1) * (show A from a) =
    res prm s * (t.fst.1 * (show A from a)) from mul_assoc _ _ _

private local instance : IsScalarTower S T BS where
  smul_assoc s t b := show (s * t.fst.2) * (show S from b) =
    s * (t.fst.2 * (show S from b)) from mul_assoc _ _ _

/-- An isomorphism in `ModuleCat T` from a linear equivalence of its objects. -/
private noncomputable def isoOfLinearEquiv {X Y : ModuleCat.{0} T} (e : X ≃ₗ[T] Y) : X ≅ Y where
  hom := ModuleCat.ofHom e.toLinearMap
  inv := ModuleCat.ofHom e.symm.toLinearMap
  hom_inv_id := by ext x; exact e.left_inv x
  inv_hom_id := by ext x; exact e.right_inv x

private noncomputable def tensorTopIso (Y : ModuleCat.{0} S) :
    ModuleCat.of T (TA ⊗[S] Y) ≅ Top prm (ModuleCat.of A (A ⊗[S] Y)) :=
  isoOfLinearEquiv prm (X := ModuleCat.of T (TA ⊗[S] Y))
    (Y := Top prm (ModuleCat.of A (A ⊗[S] Y)))
    { toFun := fun x => x
      invFun := fun x => x
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' t x := by
        induction x using TensorProduct.inductionOn with
        | tmul a y => rfl
        | add a b ha hb =>
          rw [smul_add]
          erw [smul_add]
          exact congrArg₂ (· + ·) ha hb }

private noncomputable def tensorBotIso (Y : ModuleCat.{0} S) :
    ModuleCat.of T (BS ⊗[S] Y) ≅ Bot prm Y :=
  isoOfLinearEquiv prm (X := ModuleCat.of T (BS ⊗[S] Y)) (Y := Bot prm Y)
    { toFun x := TensorProduct.lid S Y x
      invFun y := (TensorProduct.lid S Y).symm y
      left_inv := (TensorProduct.lid S Y).left_inv
      right_inv := (TensorProduct.lid S Y).right_inv
      map_add' := (TensorProduct.lid S Y).map_add
      map_smul' t x := by
        induction x using TensorProduct.inductionOn with
        | tmul b y =>
          change TensorProduct.lid S Y ((t.fst.2 * (show S from b)) ⊗ₜ[S] y) =
            t.fst.2 • TensorProduct.lid S Y ((show S from b) ⊗ₜ[S] y)
          rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul, mul_smul]
        | add a b ha hb =>
          rw [smul_add]
          erw [(TensorProduct.lid S Y).map_add, (TensorProduct.lid S Y).map_add, smul_add]
          exact congrArg₂ (· + ·) ha hb }

private theorem bottom_infl_hasPDLT (n : ℕ) (hn : 0 < n) (Y : ModuleCat.{0} S)
    (hY : HasProjectiveDimensionLT Y (n + 1)) :
    HasProjectiveDimensionLT (Bot prm Y) (n + 1) := by
  let S₁ : TA →ₗ[S] P := (colTop prm).restrictScalars S
  let S₂ : P →ₗ[S] BS := (colBottom prm).restrictScalars S
  let i : ModuleCat.of T (TA ⊗[S] Y) ⟶ ModuleCat.of T (P ⊗[S] Y) :=
    ModuleCat.ofHom (AlgebraTensorModule.rTensor S Y (colTop prm))
  let p : ModuleCat.of T (P ⊗[S] Y) ⟶ ModuleCat.of T (BS ⊗[S] Y) :=
    ModuleCat.ofHom (AlgebraTensorModule.rTensor S Y (colBottom prm))
  let C : ShortComplex (ModuleCat.{0} T) := .mk i p (by
    apply ModuleCat.hom_ext
    change (AlgebraTensorModule.rTensor S Y (colBottom prm)).comp
      (AlgebraTensorModule.rTensor S Y (colTop prm)) = 0
    apply AlgebraTensorModule.ext
    intro x y
    change (colBottom prm (colTop prm x) ⊗ₜ[S] y) = 0
    rw [show colBottom prm (colTop prm x) = 0 from rfl, zero_tmul])
  have : Module.Flat S Y := (isFlat_iff_flat Y).mp (flat_of_vonNeumannRegular vnr Y)
  have hC : C.ShortExact := ModuleCat.shortComplex_shortExact C
    (show Function.Exact (S₁.rTensor Y) (S₂.rTensor Y) from
      Module.Flat.rTensor_exact Y (col_exact prm))
    (show Function.Injective (S₁.rTensor Y) from
      Module.Flat.rTensor_preserves_injective_linearMap S₁ (colTop_injective prm))
    (show Function.Surjective (S₂.rTensor Y) from
      LinearMap.rTensor_surjective Y (colBottom_surjective prm))
  have hTop : Projective C.X₁ :=
    (projective_of_top prm (ModuleCat.of A (A ⊗[S] Y))).of_iso (tensorTopIso prm Y).symm
  have hTop1 : HasProjectiveDimensionLT C.X₁ 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp hTop
  have : Module.Flat S P := (isFlat_iff_flat P).mp (flat_of_vonNeumannRegular vnr P)
  have : Module.Projective T P := TriGlDim.projective_colTwo
  have hP : HasProjectiveDimensionLT C.X₂ (n + 1) :=
    hasProjectiveDimensionLT_tensor_of_flat_projective n Y hY
  have := hC.hasProjectiveDimensionLT_X₃ n
    (hasProjectiveDimensionLT_of_ge C.X₁ 1 n (by omega)) hP
  exact hasProjectiveDimensionLT_of_iso (tensorBotIso prm Y) (n + 1)


private noncomputable def topDiag (a : A) : T := TrivSqZeroExt.inl (a, 0)

@[simp] private theorem topDiag_add (a b : A) :
    topDiag prm (a + b) = topDiag prm a + topDiag prm b := by
  rw [topDiag, topDiag, topDiag, ← TrivSqZeroExt.inl_add]
  simp

@[simp] private theorem topDiag_mul (a b : A) :
    topDiag prm (a * b) = topDiag prm a * topDiag prm b := by
  rw [topDiag, topDiag, topDiag, ← TrivSqZeroExt.inl_mul]
  simp

@[simp] private theorem topDiag_zero : topDiag prm 0 = 0 := TrivSqZeroExt.inl_zero _

private theorem topDiag_one_add_eTwo : topDiag prm 1 + eTwo prm = 1 := by
  rw [topDiag, eTwo, ← TrivSqZeroExt.inl_add]
  convert TrivSqZeroExt.inl_one (TriBimod A S N) using 2
  simp

private theorem mul_topDiag_one (t : T) :
    t * topDiag prm 1 = topDiag prm t.fst.1 := by
  apply TrivSqZeroExt.ext
  · rw [TrivSqZeroExt.fst_mul, topDiag, TrivSqZeroExt.fst_inl, topDiag, TrivSqZeroExt.fst_inl]
    exact Prod.ext (mul_one _) (mul_zero _)
  · simp [topDiag, TrivSqZeroExt.snd_mul, TriBimod.op_smul_def]

private theorem bottomHom_topDiag (a : A) : bottomHom prm (topDiag prm a) = 0 := rfl

private noncomputable abbrev TopKernel (M : ModuleCat.{0} T) := LinearMap.ker (bottomInfl prm M).hom

private noncomputable local instance (M : ModuleCat.{0} T) : Module A (TopKernel prm M) where
  smul a x := ⟨topDiag prm a • x.val, by
    change (bottomInfl prm M).hom (topDiag prm a • x.val) = 0
    rw [LinearMap.map_smul, show (topDiag prm a) • ((bottomInfl prm M).hom x.val) = 0 from
      show bottomHom prm (topDiag prm a) •
          (show Bottom prm M from (bottomInfl prm M).hom x.val) = 0 by
        rw [bottomHom_topDiag, zero_smul]]⟩
  one_smul x := by
    apply Subtype.ext
    change topDiag prm 1 • x.val = x.val
    have hx : eTwo prm • x.val = 0 :=
      congrArg Subtype.val (show (bottomInfl prm M).hom x.val = 0 from x.property)
    have h := congrArg (fun t : T => t • x.val) (topDiag_one_add_eTwo prm)
    rwa [add_smul, hx, add_zero, one_smul] at h
  mul_smul a b x := Subtype.ext (by
    change topDiag prm (a * b) • x.val = _; rw [topDiag_mul, mul_smul]; rfl)
  smul_add a x y := Subtype.ext (smul_add (topDiag prm a) x.val y.val)
  smul_zero a := Subtype.ext (smul_zero (topDiag prm a))
  add_smul a b x := Subtype.ext (by
    change topDiag prm (a + b) • x.val = _; rw [topDiag_add, add_smul]; rfl)
  zero_smul x := Subtype.ext (by
    change topDiag prm 0 • x.val = _; rw [topDiag_zero, zero_smul]; rfl)

private noncomputable def topKernelIso (M : ModuleCat.{0} T) :
    Top prm (ModuleCat.of A (TopKernel prm M)) ≅ ModuleCat.of T (TopKernel prm M) :=
  isoOfLinearEquiv prm (X := Top prm (ModuleCat.of A (TopKernel prm M)))
    (Y := ModuleCat.of T (TopKernel prm M))
    { toFun x := x
      invFun x := x
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' t x := Subtype.ext (by
        change topDiag prm t.fst.1 • x.val = t • x.val
        have h := congrArg (fun y : TopKernel prm M => (y : M)) (one_smul A x)
        change topDiag prm 1 • x.val = x.val at h
        rw [← mul_topDiag_one, mul_smul, h]) }

private theorem globalDimension_le_of_coeff (n : ℕ) (hn : 0 < n)
    (h : globalDimension.{0} S ≤ n) : globalDimension.{0} T ≤ n := by
  rw [globalDimension_le_iff] at h ⊢
  intro M
  have hsurj : Function.Surjective (bottomInfl prm M).hom := fun ⟨y, x, hx⟩ =>
    ⟨x, Subtype.ext hx⟩
  have hC := (bottomInfl prm M).hom.shortExact_shortComplexKer hsurj
  have hK : Projective (ModuleCat.of T (TopKernel prm M)) :=
    (projective_of_top prm (ModuleCat.of A (TopKernel prm M))).of_iso (topKernelIso prm M)
  have hK1 : HasProjectiveDimensionLT (ModuleCat.of T (TopKernel prm M)) 1 :=
    projective_iff_hasProjectiveDimensionLT_one.mp hK
  exact hC.hasProjectiveDimensionLT_X₂ (n + 1)
    (hasProjectiveDimensionLT_of_ge _ 1 (n + 1) (by omega))
    (bottom_infl_hasPDLT prm n hn (Bottom prm M) (h (Bottom prm M)))

end R_39

/-- Chase's ring has left global dimension equal to that of its bottom coefficient ring. -/
theorem R_39.globalDimension_eq_S (prm : R_39.Param) :
    globalDimension.{0} (R_39 prm) = globalDimension.{0} S_39 := by
  change globalDimension.{0} (Triangular (A_39 prm) S_39 (R_39N prm)) = _
  have hS : (2 : WithBot ℕ∞) ≤ globalDimension.{0} S_39 :=
    two_le_globalDimension_pi (ZMod 2)
  refine le_antisymm
    (le_of_forall_natCast_le_withBot (fun h => (globalDimension_ne_bot S_39 h).elim) ?_)
    (le_of_forall_natCast_le_withBot (fun h => (globalDimension_ne_bot (R_39 prm) h).elim)
      (R_39.coeff_globalDimension_le prm))
  intro n hn
  apply R_39.globalDimension_le_of_coeff prm n _ hn
  have h : (2 : WithBot ℕ∞) ≤ n := hS.trans hn
  exact Nat.pos_of_ne_zero fun hn => by subst n; norm_num at h

/-- **`DIM_000004` (left) for `RING_000039`: `l.gl.dim R_39 = alephIndex 𝔠 + 1`**, for every
parameter. -/
@[dart_ring_fact]
theorem R_39_globalDimension_eq (prm : R_39.Param) :
    globalDimension.{0} (R_39 prm) =
      ((alephIndexENat Cardinal.continuum.{0} + 1 : ℕ∞) : WithBot ℕ∞) :=
  (R_39.globalDimension_eq_S prm).trans <| globalDimension_pi_eq (fun _ : ℕ ↦ ZMod 2) fun _ ↦
    Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum

end DartLean
