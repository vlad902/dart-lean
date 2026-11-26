module

public import DartLean.Slop.Rings.R_196.WGDBase

@[expose] public section

/-! # `R_196` weak global dimension: the standard resolution over `A8`

For a left `A8`-module `U` (any universe) the rational complex
`0 → (Fin 8 → A8 ⊗ U) →ᵈ A8 ⊗ U →ᵋ U → 0`, `d(eᵢ ⊗ a ⊗ u) = a xᵢ ⊗ u − a ⊗ xᵢ u`,
`ε(a ⊗ u) = a u`, is exact (`dF_injective`, `exact_dF_εF`).

The proof is by a contracting homotopy `s(a ⊗ u) = δ(a)(u)`, where `δ` is the derivation of
`A8` into the bimodule `LF U = Hom_ℚ(U, Fin 8 → A8 ⊗ U)` with `δ(xᵢ)(u) = eᵢ ⊗ 1 ⊗ u`; `δ` is
the second component of the ring map `A8 → A8 ⋉ LF U`, `xᵢ ↦ (xᵢ, δ(xᵢ))`.  Then `s d = 1`
and `d s = 1 − (1 ⊗ ε)`.
-/

namespace DartLean.R_196.WGD

open FreeField R196 TensorProduct TrivSqZeroExt MulOpposite

variable (U : Type*) [AddCommGroup U] [Module ℚ U]

/-- `Fin 8 → A8 ⊗ U`, the rational model of `F ⊗ E ⊗ U`. -/
abbrev TF := Fin 8 → A8 ⊗[ℚ] U

/-- Left multiplication by `a` on the first factor of `A8 ⊗ U`. -/
noncomputable def lmulF (a : A8) : A8 ⊗[ℚ] U →ₗ[ℚ] A8 ⊗[ℚ] U :=
  LinearMap.rTensor U (LinearMap.mulLeft ℚ a)

/-- `lmulF` on `TF U`. -/
noncomputable def lmulTF (a : A8) : TF U →ₗ[ℚ] TF U := LinearMap.piMap fun _ => lmulF U a

variable {U}

@[simp] theorem lmulF_tmul (a b : A8) (u : U) : lmulF U a (b ⊗ₜ u) = (a * b) ⊗ₜ u := rfl

theorem lmulTF_single (a : A8) (i : Fin 8) (x : A8 ⊗[ℚ] U) :
    lmulTF U a (Pi.single i x) = Pi.single i (lmulF U a x) := piMap_single _ _ _

theorem lmulF_mul (a b : A8) : lmulF U (a * b) = lmulF U a ∘ₗ lmulF U b := by
  rw [lmulF, lmulF, lmulF, ← LinearMap.rTensor_comp]; congr 1; ext; simp

theorem lmulTF_mul (a b : A8) : lmulTF U (a * b) = lmulTF U a ∘ₗ lmulTF U b :=
  LinearMap.ext fun t => funext fun i => by simp [lmulTF, lmulF_mul]

theorem lmulF_add (a b : A8) : lmulF U (a + b) = lmulF U a + lmulF U b := by
  rw [lmulF, lmulF, lmulF, ← LinearMap.rTensor_add]; congr 1; ext; simp [add_mul]

theorem lmulTF_add (a b : A8) : lmulTF U (a + b) = lmulTF U a + lmulTF U b :=
  LinearMap.ext fun t => funext fun i => by simp [lmulTF, lmulF_add]

theorem lmulF_one : lmulF U (1 : A8) = LinearMap.id := by
  rw [lmulF]; ext; simp

theorem lmulF_zero : lmulF U (0 : A8) = 0 := by
  rw [lmulF]; ext; simp

theorem lmulF_algebraMap (q : ℚ) : lmulF U (algebraMap ℚ A8 q) = q • LinearMap.id := by
  rw [lmulF]; ext a u
  simp [← Algebra.smul_def, smul_tmul']

theorem lmulTF_algebraMap (q : ℚ) (t : TF U) : lmulTF U (algebraMap ℚ A8 q) t = q • t := by
  ext i; simp [lmulTF, lmulF_algebraMap]

variable (U) in
/-- The bimodule `Hom_ℚ(U, TF U)`: `(a • φ)(u) = a φ(u)`, `(op b • φ)(u) = φ(b u)`. -/
def LF := U →ₗ[ℚ] TF U

noncomputable instance : AddCommGroup (LF U) := inferInstanceAs (AddCommGroup (U →ₗ[ℚ] TF U))

noncomputable instance : Module ℚ (LF U) := inferInstanceAs (Module ℚ (U →ₗ[ℚ] TF U))

/-- The underlying linear map. -/
def LF.toLin (φ : LF U) : U →ₗ[ℚ] TF U := φ

/-- Construct an element of `LF U`. -/
def LF.ofLin (φ : U →ₗ[ℚ] TF U) : LF U := φ

theorem LF.ext {φ ψ : LF U} (h : ∀ u, φ.toLin u = ψ.toLin u) : φ = ψ := LinearMap.ext h

@[simp] theorem LF.toLin_add (φ ψ : LF U) : (φ + ψ).toLin = φ.toLin + ψ.toLin := rfl
@[simp] theorem LF.toLin_zero : (0 : LF U).toLin = 0 := rfl
@[simp] theorem LF.toLin_smul (q : ℚ) (φ : LF U) : (q • φ).toLin = q • φ.toLin := rfl
@[simp] theorem LF.toLin_ofLin (φ : U →ₗ[ℚ] TF U) : (LF.ofLin φ).toLin = φ := rfl

noncomputable instance : Module A8 (LF U) where
  smul a φ := LF.ofLin (lmulTF U a ∘ₗ φ.toLin)
  one_smul φ := LF.ext fun u => by
    change lmulTF U 1 (φ.toLin u) = _
    simp [lmulTF, lmulF_one]
  mul_smul a b φ := LF.ext fun u => by
    change lmulTF U (a * b) (φ.toLin u) = lmulTF U a (lmulTF U b (φ.toLin u))
    rw [lmulTF_mul]; rfl
  smul_zero a := LF.ext fun u => by
    change lmulTF U a 0 = 0; simp
  smul_add a φ ψ := LF.ext fun u => by
    change lmulTF U a (φ.toLin u + ψ.toLin u) = lmulTF U a (φ.toLin u) + lmulTF U a (ψ.toLin u)
    simp
  add_smul a b φ := LF.ext fun u => by
    change lmulTF U (a + b) (φ.toLin u) = lmulTF U a (φ.toLin u) + lmulTF U b (φ.toLin u)
    rw [lmulTF_add]; rfl
  zero_smul φ := LF.ext fun u => by
    change lmulTF U 0 (φ.toLin u) = 0
    funext i; simp [lmulTF, lmulF_zero]

theorem LF.smul_apply (a : A8) (φ : LF U) (u : U) :
    (a • φ).toLin u = lmulTF U a (φ.toLin u) := rfl

/-- `δ(xᵢ)(u) = eᵢ ⊗ 1 ⊗ u`. -/
noncomputable def δgenF (i : Fin 8) : LF U :=
  LF.ofLin (LinearMap.single ℚ (fun _ : Fin 8 => A8 ⊗[ℚ] U) i ∘ₗ TensorProduct.mk ℚ A8 U 1)

theorem δgenF_apply (i : Fin 8) (u : U) : (δgenF i : LF U).toLin u = Pi.single i (1 ⊗ₜ u) := rfl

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

noncomputable instance : Module A8ᵐᵒᵖ (LF U) where
  smul b φ := LF.ofLin (φ.toLin ∘ₗ actU b.unop)
  one_smul φ := LF.ext fun u => by
    change φ.toLin ((1 : A8) • u) = _; rw [one_smul]
  mul_smul a b φ := LF.ext fun u => by
    change φ.toLin ((b.unop * a.unop) • u) = φ.toLin (b.unop • a.unop • u)
    rw [mul_smul]
  smul_zero a := LF.ext fun u => rfl
  smul_add a φ ψ := LF.ext fun u => rfl
  add_smul a b φ := LF.ext fun u => by
    change φ.toLin ((a.unop + b.unop) • u) = φ.toLin (a.unop • u) + φ.toLin (b.unop • u)
    rw [add_smul, map_add]
  zero_smul φ := LF.ext fun u => by
    change φ.toLin ((0 : A8) • u) = 0; rw [zero_smul, map_zero]

theorem LF.op_smul_apply (b : A8) (φ : LF U) (u : U) :
    (op b • φ).toLin u = φ.toLin (b • u) := rfl

instance : SMulCommClass A8 A8ᵐᵒᵖ (LF U) where
  smul_comm _ _ _ := LF.ext fun _ => rfl

variable (U) in
/-- The ring map `A8 → A8 ⋉ LF U`, `xᵢ ↦ (xᵢ, δ(xᵢ))`. -/
noncomputable def gF : A8 →+* TrivSqZeroExt A8 (LF U) :=
  liftA8 ((inlHom A8 (LF U)).comp (algebraMap ℚ A8)) fun i => inl (gen i) + inr (δgenF i)

theorem gF_fst (a : A8) : (gF U a).fst = a := by
  have : (fstRH).comp (gF U) = RingHom.id A8 :=
    ringHom_ext_A8 fun i => by simp [gF, liftA8_ι, gen]
  exact RingHom.congr_fun this a

variable (U) in
/-- The derivation `δ : A8 → LF U`. -/
noncomputable def δF (a : A8) : LF U := (gF U a).snd

theorem δF_mul (a b : A8) : δF U (a * b) = a • δF U b + op b • δF U a := by
  simp only [δF, map_mul, snd_mul, gF_fst]

theorem δF_add (a b : A8) : δF U (a + b) = δF U a + δF U b := by
  simp only [δF, map_add, snd_add]

theorem δF_algebraMap (q : ℚ) : δF U (algebraMap ℚ A8 q) = 0 := by
  simp only [δF, gF, liftA8_algebraMap, RingHom.comp_apply, inlHom_apply, snd_inl]

theorem δF_gen (i : Fin 8) : δF U (gen i) = δgenF i := by
  simp [δF, gF, gen, liftA8_ι]

theorem δF_smul (q : ℚ) (a : A8) : δF U (q • a) = q • δF U a := by
  rw [Algebra.smul_def, δF_mul, δF_algebraMap, smul_zero, add_zero]
  refine LF.ext fun u => ?_
  rw [LF.smul_apply, lmulTF_algebraMap]; rfl

variable (U) in
/-- `δ` as a `ℚ`-linear map into `Hom_ℚ(U, TF U)`. -/
noncomputable def δFlin : A8 →ₗ[ℚ] U →ₗ[ℚ] TF U where
  toFun a := (δF U a).toLin
  map_add' a b := by rw [δF_add]; rfl
  map_smul' q a := by rw [δF_smul]; rfl

variable (U) in
/-- The contracting homotopy `s(a ⊗ u) = δ(a)(u)`. -/
noncomputable def sF : A8 ⊗[ℚ] U →ₗ[ℚ] TF U := TensorProduct.lift (δFlin U)

theorem sF_tmul (a : A8) (u : U) : sF U (a ⊗ₜ u) = (δF U a).toLin u := rfl

variable (U) in
/-- The differential `d(eᵢ ⊗ a ⊗ u) = a xᵢ ⊗ u − a ⊗ xᵢ u`. -/
noncomputable def dF : TF U →ₗ[ℚ] A8 ⊗[ℚ] U :=
  dd (fun i => LinearMap.mulRight ℚ (gen i)) (fun i => actU (gen i))

theorem dF_single (i : Fin 8) (a : A8) (u : U) :
    dF U (Pi.single i (a ⊗ₜ u)) = (a * gen i) ⊗ₜ u - a ⊗ₜ (gen i • u) := by
  rw [dF, dd_single_tmul]; rfl

theorem dF_lmulTF (a : A8) (t : TF U) : dF U (lmulTF U a t) = lmulF U a (dF U t) := by
  have := rTensor_comp_dd (U := U) (LinearMap.mulLeft ℚ a)
    (fun i => LinearMap.mulRight ℚ (gen i)) (fun i => LinearMap.mulRight ℚ (gen i))
    (fun i => actU (gen i)) (fun i b => by simp [mul_assoc])
  exact (LinearMap.congr_fun this t).symm

variable (U) in
/-- The augmentation `ε(a ⊗ u) = a u`. -/
noncomputable def εF : A8 ⊗[ℚ] U →ₗ[ℚ] U :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (a : A8) (u : U) => a • u) add_smul
    (fun q a u => by rw [smul_assoc]) smul_add (fun q a u => by rw [smul_comm]))

@[simp] theorem εF_tmul (a : A8) (u : U) : εF U (a ⊗ₜ u) = a • u := rfl

theorem sF_dF : (sF U).comp (dF U) = LinearMap.id := by
  refine pi_tensor_ext fun i a u => ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, dF_single, map_sub, sF_tmul, δF_mul,
    LF.smul_apply, LF.op_smul_apply, δF_gen, δgenF_apply, LF.toLin_add, LinearMap.add_apply,
    lmulTF_single, lmulF_tmul, mul_one, add_sub_cancel_right]

theorem dF_sF_tmul (a : A8) (u : U) :
    dF U ((δF U a).toLin u) = a ⊗ₜ u - (1 : A8) ⊗ₜ (a • u) := by
  induction a using FreeAlgebra.induction generalizing u with
  | grade0 q =>
    rw [δF_algebraMap, LF.toLin_zero, LinearMap.zero_apply, map_zero, algebraMap_smul,
      Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self]
  | grade1 i =>
    rw [show FreeAlgebra.ι ℚ i = gen i from rfl, δF_gen, δgenF_apply, dF_single, one_mul]
  | mul a b ha hb =>
    rw [δF_mul, LF.toLin_add, LinearMap.add_apply, LF.smul_apply, LF.op_smul_apply, map_add,
      dF_lmulTF, hb, ha, map_sub, lmulF_tmul, lmulF_tmul, mul_one, mul_smul]
    abel
  | add a b ha hb =>
    rw [δF_add, LF.toLin_add, LinearMap.add_apply, map_add, ha, hb, add_tmul, add_smul,
      tmul_add]
    abel

theorem dF_sF (x : A8 ⊗[ℚ] U) : dF U (sF U x) = x - (1 : A8) ⊗ₜ (εF U x) := by
  have : (dF U).comp (sF U) = LinearMap.id - (TensorProduct.mk ℚ A8 U 1).comp (εF U) :=
    TensorProduct.ext' fun a u => by simp [sF_tmul, dF_sF_tmul]
  exact LinearMap.congr_fun this x

variable (U) in
theorem dF_injective : Function.Injective (dF U) :=
  Function.LeftInverse.injective (g := sF U) fun t => LinearMap.congr_fun sF_dF t

variable (U) in
theorem exact_dF_εF : Function.Exact (dF U) (εF U) := by
  intro x
  constructor
  · intro hx
    refine ⟨sF U x, ?_⟩
    rw [dF_sF, hx, tmul_zero, sub_zero]
  · rintro ⟨t, rfl⟩
    have : (εF U).comp (dF U) = 0 := pi_tensor_ext fun i a u => by
      simp [dF_single, mul_smul]
    exact LinearMap.congr_fun this t

variable (U) in
theorem εF_surjective : Function.Surjective (εF U) := fun u => ⟨1 ⊗ₜ u, by simp⟩

end DartLean.R_196.WGD
