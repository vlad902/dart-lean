module

public import DartLean.Slop.Rings.R_196.WGDFree
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Batteries.Linter.Basic
public import Batteries.Linter.Misc
public import DartLean.Slop.Radicals.RatHomCentral

@[expose] public section

/-! # `R_196` weak global dimension: `Tor₁` over `A8` of a right `W`-module

Let `M` be a rational vector space with a right action of `W = V ⊔ V` (the universal
localization of `A8` at the generic matrices `X, X'`).  With
`d(eᵢ ⊗ m ⊗ w) = m xᵢ ⊗ w − m ⊗ xᵢ w` on `Fin 8 → M ⊗ W` and `μ(m ⊗ w) = m w`:

* `sW_dW`, `dW_sW` — the sequence `0 → (Fin 8 → M ⊗ W) → M ⊗ W → M → 0` is split exact, via
  `s(m ⊗ w) = −δ(w)(m)` for the derivation `δ : W → Hom_ℚ(M, Fin 8 → M ⊗ W)`,
  `δ(xᵢ)(m) = eᵢ ⊗ m ⊗ 1` (the second component of the ring map `W → W ⋉ Hom(M, …)` given by
  the universal property of `W`).  This is `Tor₁^{A8}(M, W) = 0`, `M ⊗_{A8} W = M`
  (Bergman–Dicks, *Universal derivations and universal ring constructions*, Pacific J. Math. 79
  (1978), Prop. 5.1(iv)), done over `ℚ`.
* `ker_dU`, `dU_surjective`, `dU_ι'` — for a left `A8`-module `U` and a surjection
  `π : W → U` with kernel `W h`, `h = x₁₁`, onto which right multiplication by `h` on `M` is
  surjective, the complex `Fin 8 → M ⊗ U → M ⊗ U` is surjective with kernel
  `{eₒ ⊗ m ⊗ π 1 | m h = 0}`.
-/

namespace DartLean.R_196.WGD

open FreeField R196 TensorProduct TrivSqZeroExt MulOpposite

/-- `W` as a `ℚ`-algebra, through `ℚ → A8 → W`. -/
noncomputable scoped instance algW : Algebra ℚ W :=
  (toW.comp (algebraMap ℚ A8)).toAlgebra' (DartLean.rat_commute _)

theorem algebraMap_W (q : ℚ) : algebraMap ℚ W q = toW (algebraMap ℚ A8 q) := rfl

/-- `h = x₁₁` in `W`. -/
noncomputable abbrev hW : W := toW (gen 0)

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

/-! ### Right multiplication on `M ⊗ W` -/

variable (M) in
/-- `Fin 8 → M ⊗ W`. -/
abbrev TW := Fin 8 → M ⊗[ℚ] W

variable (M) in
/-- Right multiplication by `b` on the `W`-factor. -/
noncomputable def rmulW (b : W) : M ⊗[ℚ] W →ₗ[ℚ] M ⊗[ℚ] W :=
  LinearMap.lTensor M (LinearMap.mulRight ℚ b)

variable (M) in
/-- `rmulW` on `TW M`. -/
noncomputable def rmulTW (b : W) : TW M →ₗ[ℚ] TW M := LinearMap.piMap fun _ => rmulW M b

@[simp] theorem rmulW_tmul (b : W) (m : M) (w : W) : rmulW M b (m ⊗ₜ w) = m ⊗ₜ (w * b) := rfl

theorem rmulTW_single (b : W) (i : Fin 8) (x : M ⊗[ℚ] W) :
    rmulTW M b (Pi.single i x) = Pi.single i (rmulW M b x) := piMap_single _ _ _

theorem rmulW_mul (a b : W) : rmulW M (a * b) = rmulW M b ∘ₗ rmulW M a := by
  rw [rmulW, rmulW, rmulW, ← LinearMap.lTensor_comp]; congr 1; ext; simp [mul_assoc]

theorem rmulW_add (a b : W) : rmulW M (a + b) = rmulW M a + rmulW M b := by
  rw [rmulW, rmulW, rmulW, ← LinearMap.lTensor_add]; congr 1; ext; simp [mul_add]

theorem rmulW_one : rmulW M (1 : W) = LinearMap.id := by rw [rmulW]; ext; simp

theorem rmulW_zero : rmulW M (0 : W) = 0 := by rw [rmulW]; ext; simp

theorem rmulTW_mul (a b : W) : rmulTW M (a * b) = rmulTW M b ∘ₗ rmulTW M a :=
  LinearMap.ext fun t => funext fun i => by simp [rmulTW, rmulW_mul]

theorem rmulTW_add (a b : W) : rmulTW M (a + b) = rmulTW M a + rmulTW M b :=
  LinearMap.ext fun t => funext fun i => by simp [rmulTW, rmulW_add]

theorem rmulW_sum {ι : Type*} (s : Finset ι) (f : ι → W) (x : M ⊗[ℚ] W) :
    rmulW M (∑ k ∈ s, f k) x = ∑ k ∈ s, rmulW M (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rmulW_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rmulW_add,
      LinearMap.add_apply, ih]

/-! ### The bimodule `LW ρ = Hom_ℚ(M, TW M)` -/

variable (ρ : Wᵐᵒᵖ →+* Module.End ℚ M)

/-- `Hom_ℚ(M, TW M)` with `(a • φ)(m) = φ(m a)`, `(op b • φ)(m) = φ(m) b`. -/
@[nolint unusedArguments]
def LW (_ρ : Wᵐᵒᵖ →+* Module.End ℚ M) := M →ₗ[ℚ] TW M

noncomputable instance : AddCommGroup (LW ρ) := inferInstanceAs (AddCommGroup (M →ₗ[ℚ] TW M))

noncomputable instance : Module ℚ (LW ρ) := inferInstanceAs (Module ℚ (M →ₗ[ℚ] TW M))

variable {ρ}

/-- The underlying linear map. -/
def LW.toLin (φ : LW ρ) : M →ₗ[ℚ] TW M := φ

/-- Construct an element of `LW ρ`. -/
def LW.ofLin (φ : M →ₗ[ℚ] TW M) : LW ρ := φ

theorem LW.ext {φ ψ : LW ρ} (h : ∀ m, φ.toLin m = ψ.toLin m) : φ = ψ := LinearMap.ext h

@[simp] theorem LW.toLin_add (φ ψ : LW ρ) : (φ + ψ).toLin = φ.toLin + ψ.toLin := rfl
@[simp] theorem LW.toLin_zero : (0 : LW ρ).toLin = 0 := rfl
@[simp] theorem LW.toLin_smul (q : ℚ) (φ : LW ρ) : (q • φ).toLin = q • φ.toLin := rfl
@[simp] theorem LW.toLin_ofLin (φ : M →ₗ[ℚ] TW M) : (LW.ofLin φ : LW ρ).toLin = φ := rfl

noncomputable instance : Module W (LW ρ) where
  smul a φ := LW.ofLin (φ.toLin ∘ₗ ρ (op a))
  one_smul φ := LW.ext fun m => by
    change φ.toLin (ρ (op 1) m) = _; rw [op_one, map_one]; rfl
  mul_smul a b φ := LW.ext fun m => by
    change φ.toLin (ρ (op (a * b)) m) = φ.toLin (ρ (op b) (ρ (op a) m))
    rw [op_mul, map_mul]; rfl
  smul_zero a := LW.ext fun m => rfl
  smul_add a φ ψ := LW.ext fun m => rfl
  add_smul a b φ := LW.ext fun m => by
    change φ.toLin (ρ (op (a + b)) m) = φ.toLin (ρ (op a) m) + φ.toLin (ρ (op b) m)
    rw [op_add, map_add, LinearMap.add_apply, map_add]
  zero_smul φ := LW.ext fun m => by
    change φ.toLin (ρ (op 0) m) = 0; rw [op_zero, map_zero, LinearMap.zero_apply, map_zero]

theorem LW.smul_apply (a : W) (φ : LW ρ) (m : M) : (a • φ).toLin m = φ.toLin (ρ (op a) m) := rfl

noncomputable instance : Module Wᵐᵒᵖ (LW ρ) where
  smul b φ := LW.ofLin (rmulTW M b.unop ∘ₗ φ.toLin)
  one_smul φ := LW.ext fun m => by
    change rmulTW M 1 (φ.toLin m) = _
    funext i; simp [rmulTW, rmulW_one]
  mul_smul a b φ := LW.ext fun m => by
    change rmulTW M (b.unop * a.unop) (φ.toLin m) = rmulTW M a.unop (rmulTW M b.unop (φ.toLin m))
    rw [rmulTW_mul]; rfl
  smul_zero a := LW.ext fun m => by
    change rmulTW M a.unop 0 = 0; simp
  smul_add a φ ψ := LW.ext fun m => by
    change rmulTW M a.unop (φ.toLin m + ψ.toLin m) = _; simp; rfl
  add_smul a b φ := LW.ext fun m => by
    change rmulTW M (a.unop + b.unop) (φ.toLin m) = _
    rw [rmulTW_add]; rfl
  zero_smul φ := LW.ext fun m => by
    change rmulTW M 0 (φ.toLin m) = 0
    funext i; simp [rmulTW, rmulW_zero]

theorem LW.op_smul_apply (b : W) (φ : LW ρ) (m : M) :
    (op b • φ).toLin m = rmulTW M b (φ.toLin m) := rfl

instance : SMulCommClass W Wᵐᵒᵖ (LW ρ) where
  smul_comm _ _ _ := LW.ext fun _ => rfl

/-- `δ(xᵢ)(m) = eᵢ ⊗ m ⊗ 1`. -/
noncomputable def δgenW (i : Fin 8) : LW ρ :=
  LW.ofLin (LinearMap.single ℚ (fun _ : Fin 8 => M ⊗[ℚ] W) i ∘ₗ (TensorProduct.mk ℚ M W).flip 1)

theorem δgenW_apply (i : Fin 8) (m : M) :
    (δgenW i : LW ρ).toLin m = Pi.single i (m ⊗ₜ 1) := rfl

variable (ρ) in
/-- The ring map `A8 → W ⋉ LW ρ`, `xᵢ ↦ (xᵢ, δ(xᵢ))`. -/
noncomputable def gW : A8 →+* TrivSqZeroExt W (LW ρ) :=
  liftA8 ((inlHom W (LW ρ)).comp (algebraMap ℚ W)) fun i => inl (toW (gen i)) + inr (δgenW i)

theorem fst_comp_gW : (fstRH).comp (gW ρ) = toW :=
  ringHom_ext_A8 fun i => by simp [gW, liftA8_ι, gen]

variable (ρ) in
/-- The extension `W → W ⋉ LW ρ` (universal property of `W`). -/
noncomputable def ΛW : W →+* TrivSqZeroExt W (LW ρ) :=
  UnivLoc.lift (gW ρ) fun n A hA => isUnit_of_isUnit_map_fst _ (by
    have : (A.map (gW ρ)).map fst = A.map toW := by
      ext i j; exact RingHom.congr_fun (fst_comp_gW (ρ := ρ)) (A i j)
    rw [this]; exact UnivLoc.isUnit_map_toLoc hA)

theorem ΛW_toW (f : A8) : ΛW ρ (toW f) = gW ρ f := UnivLoc.lift_toLoc _ _ f

theorem ΛW_fst (w : W) : (ΛW ρ w).fst = w := by
  have : (fstRH).comp (ΛW ρ) = RingHom.id W := UnivLoc.hom_ext (by
    rw [RingHom.comp_assoc, ΛW, UnivLoc.lift_comp_toLoc, fst_comp_gW]; rfl)
  exact RingHom.congr_fun this w

variable (ρ) in
/-- The derivation `δ : W → LW ρ`. -/
noncomputable def δW (w : W) : LW ρ := (ΛW ρ w).snd

theorem δW_mul (a b : W) : δW ρ (a * b) = a • δW ρ b + op b • δW ρ a := by
  simp only [δW, map_mul, snd_mul, ΛW_fst]

theorem δW_add (a b : W) : δW ρ (a + b) = δW ρ a + δW ρ b := by
  simp only [δW, map_add, snd_add]

theorem δW_zero : δW ρ 0 = 0 := by simp [δW]

theorem δW_algebraMap (q : ℚ) : δW ρ (algebraMap ℚ W q) = 0 := by
  simp only [δW, algebraMap_W, ΛW_toW, gW, liftA8_algebraMap, RingHom.comp_apply, inlHom_apply,
    snd_inl]

theorem δW_gen (i : Fin 8) : δW ρ (toW (gen i)) = δgenW i := by
  simp [δW, ΛW_toW, gW, gen, liftA8_ι]

variable (hρ : ∀ (q : ℚ) (m : M), ρ (op (algebraMap ℚ W q)) m = q • m)

include hρ in
theorem δW_smul (q : ℚ) (w : W) : δW ρ (q • w) = q • δW ρ w := by
  rw [Algebra.smul_def, δW_mul, δW_algebraMap, smul_zero, add_zero]
  refine LW.ext fun m => ?_
  rw [LW.smul_apply, hρ, map_smul]; rfl

variable (ρ) in
/-- `δ` as a `ℚ`-linear map `W → Hom_ℚ(M, TW M)`. -/
noncomputable def δWlin : W →ₗ[ℚ] M →ₗ[ℚ] TW M where
  toFun w := (δW ρ w).toLin
  map_add' a b := by rw [δW_add]; rfl
  map_smul' q a := by rw [δW_smul hρ]; rfl

variable (ρ) in
/-- The contracting homotopy `s(m ⊗ w) = −δ(w)(m)`. -/
noncomputable def sW : M ⊗[ℚ] W →ₗ[ℚ] TW M := -TensorProduct.lift (δWlin ρ hρ).flip

theorem sW_tmul (m : M) (w : W) : sW ρ hρ (m ⊗ₜ w) = -(δW ρ w).toLin m := rfl

variable (ρ) in
/-- The differential `d(eᵢ ⊗ m ⊗ w) = m xᵢ ⊗ w − m ⊗ xᵢ w`. -/
noncomputable def dW : TW M →ₗ[ℚ] M ⊗[ℚ] W :=
  dd (fun i => ρ (op (toW (gen i)))) (fun i => LinearMap.mulLeft ℚ (toW (gen i)))

theorem dW_single (i : Fin 8) (m : M) (w : W) :
    dW ρ (Pi.single i (m ⊗ₜ w)) = ρ (op (toW (gen i))) m ⊗ₜ w - m ⊗ₜ (toW (gen i) * w) := by
  rw [dW, dd_single_tmul]; rfl

theorem dW_rmulTW (b : W) (t : TW M) : dW ρ (rmulTW M b t) = rmulW M b (dW ρ t) := by
  have := lTensor_comp_dd (A := M) (LinearMap.mulRight ℚ b)
    (fun i => ρ (op (toW (gen i)))) (fun i => LinearMap.mulLeft ℚ (toW (gen i)))
    (fun i => LinearMap.mulLeft ℚ (toW (gen i))) (fun i w => by simp [mul_assoc])
  exact (LinearMap.congr_fun this t).symm

variable (ρ) in
/-- The action `μ(m ⊗ w) = m w`. -/
noncomputable def μ : M ⊗[ℚ] W →ₗ[ℚ] M :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun (m : M) (w : W) => ρ (op w) m)
    (fun m m' w => map_add _ m m') (fun q m w => map_smul _ q m)
    (fun m w w' => by rw [op_add, map_add, LinearMap.add_apply])
    (fun q m w => by
      rw [Algebra.smul_def, op_mul, map_mul, mul_apply_eq_comp, hρ, map_smul]))

theorem μ_tmul (m : M) (w : W) : μ ρ hρ (m ⊗ₜ w) = ρ (op w) m := rfl

theorem μ_rmulW (b : W) (x : M ⊗[ℚ] W) : μ ρ hρ (rmulW M b x) = ρ (op b) (μ ρ hρ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul m w => simp [μ_tmul, op_mul, mul_apply_eq_comp]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem μ_dW (t : TW M) : μ ρ hρ (dW ρ t) = 0 := by
  have : (μ ρ hρ).comp (dW ρ) = 0 := pi_tensor_ext fun i m w => by
    simp [dW_single, μ_tmul, op_mul, mul_apply_eq_comp]
  exact LinearMap.congr_fun this t

theorem sW_dW (t : TW M) : sW ρ hρ (dW ρ t) = t := by
  have : (sW ρ hρ).comp (dW ρ) = LinearMap.id := pi_tensor_ext fun i m w => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, dW_single, map_sub, sW_tmul, δW_mul,
      LW.toLin_add, LinearMap.add_apply, LW.smul_apply, LW.op_smul_apply, δW_gen, δgenW_apply,
      rmulTW_single, rmulW_tmul, one_mul]
    abel
  exact LinearMap.congr_fun this t

/-- The defect of `d ∘ δ` from the inner derivation. -/
noncomputable def Edef (w : W) (m : M) : M ⊗[ℚ] W :=
  dW ρ ((δW ρ w).toLin m) - (ρ (op w) m ⊗ₜ 1 - m ⊗ₜ w)

theorem Edef_mul (a b : W) (m : M) :
    Edef (ρ := ρ) (a * b) m = Edef (ρ := ρ) b (ρ (op a) m) + rmulW M b (Edef (ρ := ρ) a m) := by
  simp only [Edef, δW_mul, LW.toLin_add, LinearMap.add_apply, LW.smul_apply, LW.op_smul_apply,
    map_add, dW_rmulTW, map_sub, rmulW_tmul, one_mul, op_mul, map_mul, mul_apply_eq_comp]
  abel

theorem Edef_add (a b : W) (m : M) :
    Edef (ρ := ρ) (a + b) m = Edef (ρ := ρ) a m + Edef (ρ := ρ) b m := by
  simp only [Edef, δW_add, LW.toLin_add, LinearMap.add_apply, map_add, op_add, tmul_add,
    add_tmul]
  abel

theorem Edef_zero (m : M) : Edef (ρ := ρ) 0 m = 0 := by
  simp [Edef, δW_zero]

theorem Edef_one (m : M) : Edef (ρ := ρ) 1 m = 0 := by
  have h := Edef_mul (ρ := ρ) 1 1 m
  rw [mul_one, op_one, map_one, one_apply_eq_self, rmulW_one, LinearMap.id_apply] at h
  nth_rewrite 1 [← add_zero (Edef (ρ := ρ) 1 m)] at h
  exact (add_left_cancel h).symm

theorem Edef_sum {ι : Type*} (s : Finset ι) (f : ι → W) (m : M) :
    Edef (ρ := ρ) (∑ k ∈ s, f k) m = ∑ k ∈ s, Edef (ρ := ρ) (f k) m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Edef_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Edef_add, ih]

include hρ in
theorem Edef_toW (f : A8) (m : M) : Edef (ρ := ρ) (toW f) m = 0 := by
  induction f using FreeAlgebra.induction generalizing m with
  | grade0 q =>
    rw [← algebraMap_W, Edef, δW_algebraMap, LW.toLin_zero, LinearMap.zero_apply, map_zero, hρ,
      Algebra.algebraMap_eq_smul_one, smul_tmul, sub_self, sub_zero]
  | grade1 i =>
    rw [Edef, show FreeAlgebra.ι ℚ i = gen i from rfl, δW_gen, δgenW_apply, dW_single, mul_one,
      sub_self]
  | mul a b ha hb => rw [map_mul, Edef_mul, ha, hb, map_zero, add_zero]
  | add a b ha hb => rw [map_add, Edef_add, ha, hb, add_zero]

/-- The kernel of a derivation-like defect is closed under inverses of matrices. -/
theorem Edef_inv {n : ℕ} {B C : Matrix (Fin n) (Fin n) W} (hBC : B * C = 1) (hCB : C * B = 1)
    (hB : ∀ k l m, Edef (ρ := ρ) (B k l) m = 0) (i j : Fin n) (m : M) :
    Edef (ρ := ρ) (C i j) m = 0 := by
  have h1 : ∀ j, ∑ k, rmulW M (B k j) (Edef (ρ := ρ) (C i k) m) = 0 := fun j => by
    have e : Edef (ρ := ρ) ((C * B) i j) m = 0 := by
      rw [hCB, Matrix.one_apply]; split_ifs
      · exact Edef_one m
      · exact Edef_zero m
    rw [Matrix.mul_apply, Edef_sum] at e
    rw [← e]
    exact Finset.sum_congr rfl fun k _ => by rw [Edef_mul, hB, zero_add]
  calc Edef (ρ := ρ) (C i j) m
      = ∑ k, rmulW M ((B * C) k j) (Edef (ρ := ρ) (C i k) m) := by
        rw [hBC]
        simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single j]
        · simp [rmulW_one]
        · intro k _ hk; simp [hk, rmulW_zero]
        · simp
    _ = ∑ l, rmulW M (C l j) (∑ k, rmulW M (B k l) (Edef (ρ := ρ) (C i k) m)) := by
        simp only [Matrix.mul_apply, rmulW_sum, map_sum, rmulW_mul, LinearMap.comp_apply]
        exact Finset.sum_comm
    _ = 0 := by simp [h1]

include hρ in
theorem Edef_eq_zero (w : W) (m : M) : Edef (ρ := ρ) w m = 0 := by
  induction w using UnivLoc.induction generalizing m with
  | h_of r => exact Edef_toW hρ r m
  | h_inv n A hA i j =>
    exact Edef_inv (UnivLoc.map_toLoc_mul_invMat hA) (UnivLoc.invMat_mul_map_toLoc hA)
      (fun k l m => Edef_toW hρ (A k l) m) i j m
  | h_add a b ha hb => rw [Edef_add, ha, hb, add_zero]
  | h_mul a b ha hb => rw [Edef_mul, ha, hb, map_zero, add_zero]

theorem dW_sW (x : M ⊗[ℚ] W) : dW ρ (sW ρ hρ x) = x - μ ρ hρ x ⊗ₜ 1 := by
  have : (dW ρ).comp (sW ρ hρ) = LinearMap.id - ((TensorProduct.mk ℚ M W).flip 1).comp (μ ρ hρ) :=
    TensorProduct.ext' fun m w => by
      have := Edef_eq_zero hρ w m
      rw [Edef, sub_eq_zero] at this
      simp [sW_tmul, this, μ_tmul]
  exact LinearMap.congr_fun this x

include hρ in
theorem dW_injective : Function.Injective (dW ρ) :=
  Function.LeftInverse.injective (g := sW ρ hρ) fun t => sW_dW hρ t

/-! ### Passing to a quotient `U = W / W h` -/

variable {U : Type*} [AddCommGroup U] [Module A8 U] [Module ℚ U] [IsScalarTower ℚ A8 U]

variable (ρ U) in
/-- The differential on `Fin 8 → M ⊗ U`. -/
noncomputable def dU : (Fin 8 → M ⊗[ℚ] U) →ₗ[ℚ] M ⊗[ℚ] U :=
  dd (fun i => ρ (op (toW (gen i)))) (fun i => actU (gen i))

theorem dU_single (i : Fin 8) (m : M) (u : U) :
    dU ρ U (Pi.single i (m ⊗ₜ u)) = ρ (op (toW (gen i))) m ⊗ₜ u - m ⊗ₜ (gen i • u) := by
  rw [dU, dd_single_tmul]; rfl

variable (π : W →ₗ[ℚ] U) (hπ : ∀ (f : A8) (w : W), π (toW f * w) = f • π w)

include hπ in
theorem lTensor_π_dW (t : TW M) :
    LinearMap.lTensor M π (dW ρ t) = dU ρ U (LinearMap.piMap (fun _ => LinearMap.lTensor M π) t) := by
  have := lTensor_comp_dd (A := M) π (fun i => ρ (op (toW (gen i))))
    (fun i => LinearMap.mulLeft ℚ (toW (gen i))) (fun i => actU (gen i))
    (fun i w => by simp [hπ])
  exact LinearMap.congr_fun this t

/-- `ι'(m) = e₀ ⊗ m ⊗ π 1`. -/
noncomputable def ι' (m : M) : Fin 8 → M ⊗[ℚ] U := Pi.single 0 (m ⊗ₜ π 1)

variable (hex : Function.Exact (LinearMap.mulRight ℚ hW) π) (hsurj : Function.Surjective π)

omit [Module A8 U] [IsScalarTower ℚ A8 U] in
include hex in
theorem π_hW : π hW = 0 := by
  have := hex.apply_apply_eq_zero (1 : W)
  simpa using this

include hπ hex in
theorem dU_ι' {m : M} (hm : ρ (op hW) m = 0) : dU ρ U (ι' π m) = 0 := by
  rw [ι', dU_single, hm, zero_tmul, ← hπ, mul_one, π_hW π hex, tmul_zero, sub_zero]

include hρ hπ hex hsurj in
theorem ker_dU {t : Fin 8 → M ⊗[ℚ] U} (ht : dU ρ U t = 0) :
    ∃ m, ρ (op hW) m = 0 ∧ ι' π m = t := by
  classical
  have hsT : ∀ x : M ⊗[ℚ] U, ∃ y, LinearMap.lTensor M π y = x :=
    LinearMap.lTensor_surjective M hsurj
  choose lift hlift using hsT
  set t' : TW M := fun i => lift (t i)
  have ht' : LinearMap.piMap (fun _ => LinearMap.lTensor M π) t' = t := by
    funext i; simp [t', hlift]
  have h1 : LinearMap.lTensor M π (dW ρ t') = 0 := by
    rw [lTensor_π_dW π hπ, ht', ht]
  obtain ⟨v, hv⟩ := (lTensor_exact M hex hsurj (dW ρ t')).mp h1
  have hv' : rmulW M hW v = dW ρ t' := hv
  set m := μ ρ hρ v
  have hm : ρ (op hW) m = 0 := by
    rw [← μ_rmulW, hv', μ_dW]
  have key : dW ρ t' = dW ρ (rmulTW M hW (sW ρ hρ v) - (Pi.single 0 (m ⊗ₜ[ℚ] (1 : W)) : TW M)) := by
    rw [map_sub, dW_rmulTW, dW_sW, dW_single, hm, zero_tmul, ← hv', map_sub, rmulW_tmul,
      one_mul, mul_one]
    abel
  have ht'' := dW_injective hρ key
  refine ⟨-m, by rw [map_neg, hm, neg_zero], ?_⟩
  rw [← ht', ht'', map_sub]
  have hz : LinearMap.piMap (fun _ => LinearMap.lTensor M π) (rmulTW M hW (sW ρ hρ v)) = 0 := by
    funext i
    simp only [LinearMap.coe_piMap, Pi.map_apply, rmulTW, Pi.zero_apply]
    rw [rmulW, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp]
    have : π ∘ₗ LinearMap.mulRight ℚ hW = 0 := LinearMap.ext fun w => hex.apply_apply_eq_zero w
    rw [this, LinearMap.lTensor_zero, LinearMap.zero_apply]
  rw [hz, piMap_single, LinearMap.lTensor_tmul, ι', zero_sub, ← Pi.single_neg, neg_tmul]

include hρ hπ hex hsurj in
theorem dU_surjective (hM : ∀ m : M, ∃ m', ρ (op hW) m' = m) : Function.Surjective (dU ρ U) := by
  intro x
  obtain ⟨v, rfl⟩ := LinearMap.lTensor_surjective M hsurj x
  obtain ⟨m', hm'⟩ := hM (μ ρ hρ v)
  refine ⟨LinearMap.piMap (fun _ => LinearMap.lTensor M π)
    (sW ρ hρ v + (Pi.single 0 (m' ⊗ₜ[ℚ] (1 : W)) : TW M)), ?_⟩
  rw [← lTensor_π_dW π hπ, map_add, dW_sW, dW_single, hm', mul_one]
  simp only [map_add, map_sub, LinearMap.lTensor_tmul, π_hW π hex, tmul_zero]
  abel

omit [Module A8 U] [IsScalarTower ℚ A8 U] in
theorem ι'_injective (h1 : π 1 ≠ 0) {m : M} (hm : ι' π m = 0) : m = 0 := by
  have h : m ⊗ₜ[ℚ] π 1 = 0 := by
    have := congrFun hm 0
    simpa [ι'] using this
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ h1
  have := congrArg ((TensorProduct.rid ℚ M).toLinearMap ∘ₗ LinearMap.lTensor M f) h
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, map_zero] at this
  exact (smul_eq_zero.mp this).resolve_left hf

end DartLean.R_196.WGD
