module

public import DartLean.Slop.Rings.R_196.WGDLoc
public import DartLean.Slop.Dimension.TwoStepFlatChain
public import DartLean.Slop.Dimension.WeakGlobalDimSymmetric
public import DartLean.Slop.Rings.R_196.Specialize
public import DartLean.Slop.Radicals.RatHomCentral

@[expose] public section

/-! # `RING_000196` has infinite weak global dimension (`DIM_000005`)

Write `R = F ⋉ M` with `F = A8`, `M = D/W`, `h = x₁₁` and `U = {m ∈ M | m h = 0} ≅ W/Wh`, a left
`F`-module and hence a left `R`-module through `R → F`.  With `P₀ = R ⊗_ℚ U` and
`P₁ = (R ⊗_ℚ U)⁸` (free left `R`-modules) the sequence

`0 → U →ι P₁ →ᵈ P₀ →ᵋ U → 0`,  `ι(m) = e₀ ⊗ (0, m) ⊗ [h⁻¹]`,
`d(eᵢ ⊗ r ⊗ u) = r xᵢ ⊗ u − r ⊗ xᵢ u`, `ε(r ⊗ u) = r u`

is exact.  Under `R = F ⊕ M` the differential splits as the free-algebra resolution on the
`F`-part (`WGDFree.lean`) and the complex computing `Tor^F_*(M, U)` on the `M`-part, which has
`Tor₁ ≅ U` and `M ⊗_F U = 0` (`WGDLoc.lean`).  `U` is not flat: `(0, [h⁻¹]) · [h⁻¹] = 0`
is a nontrivial relation, since the specialization `W → ℚ`, `X ↦ [[0,1],[-1,0]]`, `X' ↦ X`
kills `h`.  So `U` has a nonflat two-periodic resolution and
`TwoStepFlatChain.Chain.weakGlobalDim_eq_top` gives `w.gl.dim R = ∞`.

This is the rational-tensor form of the Bergman–Dicks computation
`Tor₁^F(D/W, W/Wh) ≅ W/Wh` (G. M. Bergman, W. Dicks, *Universal derivations and universal
ring constructions*, Pacific J. Math. 79 (1978) 293–337, Prop. 5.1(iv)).
-/

namespace DartLean

namespace R_196.WGD

open FreeField R196 TensorProduct TrivSqZeroExt MulOpposite

universe u

variable {prm : R_196.Param.{u}}

/-! ### Rational structure and right `W`-action on `M = D/W` -/

noncomputable scoped instance instModuleRatM : Module ℚ (M prm) :=
  Module.compHom _ (algebraMap ℚ A8)

theorem rat_smul_mk (q : ℚ) (d : prm.D) : q • mk d = mk (φ prm (algebraMap ℚ A8 q) * d) := rfl

theorem φ_algebraMap_commute (q : ℚ) (d : prm.D) :
    φ prm (algebraMap ℚ A8 q) * d = d * φ prm (algebraMap ℚ A8 q) :=
  DartLean.rat_commute ((φ prm).comp (algebraMap ℚ A8)) q d

scoped instance : IsScalarTower ℚ A8 (M prm) where
  smul_assoc q a m := by
    change (algebraMap ℚ A8 q * a) • m = (algebraMap ℚ A8 q) • a • m
    rw [mul_smul]

scoped instance : IsScalarTower ℚ A8ᵐᵒᵖ (M prm) where
  smul_assoc q a m := by
    obtain ⟨d, rfl⟩ := mk_surjective m
    change mk (d * φ prm (q • a.unop)) = mk (φ prm (algebraMap ℚ A8 q) * (d * φ prm a.unop))
    rw [Algebra.smul_def, map_mul, ← mul_assoc, ← φ_algebraMap_commute, mul_assoc]

/-- `R` as a `ℚ`-algebra (not an instance: its `Module ℚ` structure is only defeq to
`TrivSqZeroExt.module`). -/
@[instance_reducible]
noncomputable def algT : Algebra ℚ (T prm) := TrivSqZeroExt.algebra' ℚ A8 (M prm)

scoped instance : IsScalarTower ℚ (T prm) (T prm) := @IsScalarTower.right ℚ (T prm) _ _ algT

scoped instance : SMulCommClass ℚ (T prm) (T prm) :=
  @Algebra.to_smulCommClass ℚ (T prm) _ _ algT

theorem le_mulRight (w : W) :
    Wsub prm ≤ (Wsub prm).comap (AddMonoidHom.mulRight (prm.j w)) := by
  rintro _ ⟨v, rfl⟩
  exact ⟨v * w, by simp⟩

/-- Right multiplication by `w ∈ W` on `D/W`. -/
noncomputable def rW (w : W) : M prm →ₗ[ℚ] M prm where
  toFun := QuotientAddGroup.map _ _ (AddMonoidHom.mulRight (prm.j w)) (le_mulRight w)
  map_add' := map_add _
  map_smul' q x := by
    obtain ⟨d, rfl⟩ := mk_surjective x
    change mk (φ prm (algebraMap ℚ A8 q) * d * prm.j w) =
      mk (φ prm (algebraMap ℚ A8 q) * (d * prm.j w))
    rw [mul_assoc]

theorem rW_mk (w : W) (d : prm.D) : rW w (mk d) = mk (d * prm.j w) := rfl

variable (prm) in
/-- The right `W`-action on `D/W`. -/
noncomputable def ρM : Wᵐᵒᵖ →+* Module.End ℚ (M prm) where
  toFun b := rW b.unop
  map_one' := LinearMap.ext fun x => by
    obtain ⟨d, rfl⟩ := mk_surjective x
    change mk (d * prm.j 1) = mk d; rw [map_one, mul_one]
  map_mul' a b := LinearMap.ext fun x => by
    obtain ⟨d, rfl⟩ := mk_surjective x
    change mk (d * prm.j (b.unop * a.unop)) = mk (d * prm.j b.unop * prm.j a.unop)
    rw [map_mul, mul_assoc]
  map_zero' := LinearMap.ext fun x => by
    obtain ⟨d, rfl⟩ := mk_surjective x
    change mk (d * prm.j 0) = 0; rw [map_zero, mul_zero]; rfl
  map_add' a b := LinearMap.ext fun x => by
    obtain ⟨d, rfl⟩ := mk_surjective x
    change mk (d * prm.j (a.unop + b.unop)) = mk (d * prm.j a.unop) + mk (d * prm.j b.unop)
    rw [map_add, mul_add]; rfl

theorem ρM_mk (w : W) (d : prm.D) : ρM prm (op w) (mk d) = mk (d * prm.j w) := rfl

theorem hρM (q : ℚ) (m : M prm) : ρM prm (op (algebraMap ℚ W q)) m = q • m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  rw [ρM_mk, rat_smul_mk, φ_algebraMap_commute]; rfl

theorem ρM_smul (w : W) (f : A8) (m : M prm) : ρM prm (op w) (f • m) = f • ρM prm (op w) m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  simp only [smul_mk, ρM_mk, mul_assoc]

theorem ρM_toW (f : A8) (m : M prm) : ρM prm (op (toW f)) m = op f • m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  rfl

/-! ### `U = ker(· h)` and `π : W → U`, `w ↦ [w h⁻¹]` -/

variable (prm) in
/-- `h = x₁₁` in `D`. -/
noncomputable abbrev hD : prm.D := φ prm (gen 0)

theorem hD_ne_zero : hD prm ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr (gen_ne_zero 0)

theorem j_hW : prm.j hW = hD prm := rfl

variable (prm) in
/-- `U = {m ∈ D/W | m h = 0}`, a left `A8`-submodule. -/
noncomputable def Uh : Submodule A8 (M prm) where
  carrier := {m | ρM prm (op hW) m = 0}
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq, map_add] at *; rw [ha, hb, add_zero]
  zero_mem' := map_zero _
  smul_mem' f m hm := by simp only [Set.mem_ofPred_eq] at *; rw [ρM_smul, hm, smul_zero]

theorem mem_Uh {m : M prm} : m ∈ Uh prm ↔ ρM prm (op hW) m = 0 := Iff.rfl

variable (prm) in
/-- `π(w) = [w h⁻¹]`. -/
noncomputable def πU : W →ₗ[ℚ] Uh prm where
  toFun w := ⟨mk (prm.j w * (hD prm)⁻¹), by
    rw [mem_Uh, ρM_mk, j_hW, mul_assoc, inv_mul_cancel₀ hD_ne_zero, mul_one]
    exact mk_eq_zero.mpr ⟨w, rfl⟩⟩
  map_add' a b := Subtype.ext (by
    change mk (prm.j (a + b) * _) = mk (prm.j a * _) + mk (prm.j b * _)
    rw [map_add, add_mul]; rfl)
  map_smul' q w := Subtype.ext (by
    change mk (prm.j (q • w) * _) = q • mk (prm.j w * _)
    rw [Algebra.smul_def, map_mul, rat_smul_mk, mul_assoc]; rfl)

theorem πU_coe (w : W) : (πU prm w : M prm) = mk (prm.j w * (hD prm)⁻¹) := rfl

theorem hπU (f : A8) (w : W) : πU prm (toW f * w) = f • πU prm w :=
  Subtype.ext (by
    change mk (prm.j (toW f * w) * _) = f • mk (prm.j w * _)
    rw [smul_mk, map_mul, mul_assoc]; rfl)

theorem exact_πU : Function.Exact (LinearMap.mulRight ℚ hW) (πU prm) := by
  intro w
  constructor
  · intro hw
    have h0 := congrArg Subtype.val hw
    rw [πU_coe] at h0
    obtain ⟨v, hv⟩ := mk_eq_zero.mp h0
    refine ⟨v, prm.injective ?_⟩
    simp only [LinearMap.mulRight_apply, map_mul, j_hW, hv, mul_assoc,
      inv_mul_cancel₀ hD_ne_zero, mul_one]
  · rintro ⟨v, rfl⟩
    refine Subtype.ext ?_
    rw [πU_coe, LinearMap.mulRight_apply, map_mul, j_hW, mul_assoc,
      mul_inv_cancel₀ hD_ne_zero, mul_one]
    exact mk_eq_zero.mpr ⟨v, rfl⟩

theorem πU_surjective : Function.Surjective (πU prm) := by
  rintro ⟨m, hm⟩
  obtain ⟨d, rfl⟩ := mk_surjective m
  rw [mem_Uh, ρM_mk, j_hW] at hm
  obtain ⟨w, hw⟩ := mk_eq_zero.mp hm
  refine ⟨w, Subtype.ext ?_⟩
  rw [πU_coe, hw, mul_assoc, mul_inv_cancel₀ hD_ne_zero, mul_one]

theorem ρM_hW_surjective (m : M prm) : ∃ m', ρM prm (op hW) m' = m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  exact ⟨mk (d * (hD prm)⁻¹), by
    rw [ρM_mk, j_hW, mul_assoc, inv_mul_cancel₀ hD_ne_zero, mul_one]⟩

theorem πU_one_ne_zero : πU prm 1 ≠ 0 := fun h => by
  have h0 := congrArg Subtype.val h
  rw [πU_coe, map_one, one_mul] at h0
  exact mk_inv_gen_ne_zero 0 h0

/-! ### The ring `R = A8 ⋉ M` and its modules -/

/-- `fst` as a ring map `R → A8`. -/
noncomputable abbrev fstT : T prm →+* A8 := fstRH

/-- `U` as a left `R`-module through `R → A8`. -/
noncomputable scoped instance instModuleTUh : Module (T prm) (Uh prm) :=
  Module.compHom _ (fstT (prm := prm))

theorem T_smul_Uh (r : T prm) (u : Uh prm) : r • u = r.fst • u := rfl

theorem inr_mul (n : M prm) (r : T prm) : (inr n : T prm) * r = inr (op r.fst • n) := by
  ext <;> simp

theorem mul_inr (r : T prm) (n : M prm) : r * (inr n : T prm) = inr (r.fst • n) := by
  ext <;> simp

/-- `R ⊗_ℚ U`. -/
abbrev P₀ (prm : R_196.Param.{u}) := T prm ⊗[ℚ] Uh prm

/-- `(R ⊗_ℚ U)⁸`. -/
abbrev P₁ (prm : R_196.Param.{u}) := Fin 8 → P₀ prm

/-- Linear structure maps of `R = A8 × M`. -/
noncomputable def fstL : T prm →ₗ[ℚ] A8 where
  toFun := fst
  map_add' := fst_add
  map_smul' := fst_smul

noncomputable def sndL : T prm →ₗ[ℚ] M prm where
  toFun := snd
  map_add' := snd_add
  map_smul' := snd_smul

noncomputable def inlL : A8 →ₗ[ℚ] T prm where
  toFun := inl
  map_add' := inl_add (M prm)
  map_smul' q a := (inl_smul (M prm) q a)

noncomputable def inrL : M prm →ₗ[ℚ] T prm where
  toFun := inr
  map_add' := inr_add A8
  map_smul' q a := (inr_smul A8 q a)

theorem inlL_fstL_add (r : T prm) : inlL (fstL r) + inrL (sndL r) = r := inl_fst_add_inr_snd_eq r

/-- The right action of `xᵢ` on `R`. -/
noncomputable abbrev ρT (i : Fin 8) : T prm →ₗ[ℚ] T prm :=
  LinearMap.mulRight ℚ (inl (gen i) : T prm)

/-- The `ℚ`-linear differential `P₁ → P₀`. -/
noncomputable def dRq : P₁ prm →ₗ[ℚ] P₀ prm :=
  dd ρT (fun i => actU (gen i))

theorem fst_dRq (t : P₁ prm) :
    LinearMap.rTensor _ fstL (dRq t) =
      dF (Uh prm) (LinearMap.piMap (fun _ => LinearMap.rTensor _ fstL) t) := by
  have hf : ∀ i (r : T prm), fstL (ρT i r) = LinearMap.mulRight ℚ (gen i) (fstL r) :=
    fun i r => by simp [fstL, ρT]
  have h := rTensor_comp_dd (U := Uh prm) fstL ρT (fun i => LinearMap.mulRight ℚ (gen i))
    (fun i => actU (gen i)) hf
  exact LinearMap.congr_fun h t

theorem snd_dRq (t : P₁ prm) :
    LinearMap.rTensor _ sndL (dRq t) =
      dU (ρM prm) (Uh prm) (LinearMap.piMap (fun _ => LinearMap.rTensor _ sndL) t) := by
  have hf : ∀ i (r : T prm), sndL (ρT i r) = ρM prm (op (toW (gen i))) (sndL r) :=
    fun i r => by simp [sndL, ρT, ρM_toW]
  have h := rTensor_comp_dd (U := Uh prm) sndL ρT (fun i => ρM prm (op (toW (gen i))))
    (fun i => actU (gen i)) hf
  exact LinearMap.congr_fun h t

theorem dRq_inl (t : TF (Uh prm)) :
    dRq (LinearMap.piMap (fun _ => LinearMap.rTensor _ inlL) t) =
      LinearMap.rTensor _ inlL (dF (Uh prm) t) := by
  have hf : ∀ i (a : A8), inlL (prm := prm) (LinearMap.mulRight ℚ (gen i) a) = ρT i (inlL a) :=
    fun i a => by simp [inlL, ρT]
  have h := rTensor_comp_dd (U := Uh prm) (inlL (prm := prm)) (fun i => LinearMap.mulRight ℚ (gen i)) ρT
    (fun i => actU (gen i)) hf
  exact (LinearMap.congr_fun h t).symm

theorem dRq_inr (t : Fin 8 → M prm ⊗[ℚ] Uh prm) :
    dRq (LinearMap.piMap (fun _ => LinearMap.rTensor _ inrL) t) =
      LinearMap.rTensor _ inrL (dU (ρM prm) (Uh prm) t) := by
  have hf : ∀ i (n : M prm), inrL (ρM prm (op (toW (gen i))) n) = ρT i (inrL n) :=
    fun i n => by simp [inrL, ρT, inr_mul, ρM_toW]
  have h := rTensor_comp_dd (U := Uh prm) inrL (fun i => ρM prm (op (toW (gen i)))) ρT
    (fun i => actU (gen i)) hf
  exact (LinearMap.congr_fun h t).symm

theorem split (x : P₀ prm) :
    LinearMap.rTensor _ inlL (LinearMap.rTensor _ fstL x) +
      LinearMap.rTensor _ inrL (LinearMap.rTensor _ sndL x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul r u => simp only [LinearMap.rTensor_tmul, ← add_tmul, inlL_fstL_add]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, add_add_add_comm, hx, hy]

theorem split₁ (t : P₁ prm) :
    LinearMap.piMap (fun _ => LinearMap.rTensor _ inlL)
        (LinearMap.piMap (fun _ => LinearMap.rTensor _ fstL) t) +
      LinearMap.piMap (fun _ => LinearMap.rTensor _ inrL)
        (LinearMap.piMap (fun _ => LinearMap.rTensor _ sndL) t) = t := by
  funext i; exact split (t i)

/-- Left multiplication by `r` on the first factor of `P₀`. -/
theorem smul_P₀ (r : T prm) (x : P₀ prm) :
    r • x = LinearMap.rTensor _ (LinearMap.mulLeft ℚ r) x := by
  induction x using TensorProduct.inductionOn with
  | tmul a u => rw [smul_tmul', LinearMap.rTensor_tmul]; rfl
  | add x y hx hy => rw [smul_add, hx, hy, map_add]

/-- The differential `d : P₁ → P₀` (left `R`-linear). -/
noncomputable def dR : P₁ prm →ₗ[T prm] P₀ prm where
  toFun := dRq
  map_add' := map_add _
  map_smul' r t := by
    have h := rTensor_comp_dd (U := Uh prm) (LinearMap.mulLeft ℚ r) (ρT (prm := prm))
      (ρT (prm := prm)) (fun i => actU (gen i)) (fun i a => by simp [ρT, mul_assoc])
    have h' := LinearMap.congr_fun h t
    simp only [LinearMap.comp_apply] at h'
    rw [RingHom.id_apply, smul_P₀]
    change dd (ρT (prm := prm)) (fun i => actU (gen i)) (r • t) =
      LinearMap.rTensor _ (LinearMap.mulLeft ℚ r) (dd (ρT (prm := prm)) (fun i => actU (gen i)) t)
    rw [h']
    congr 1

/-- The augmentation `ε : P₀ → U`, `ε(r ⊗ u) = r u` (left `R`-linear). -/
noncomputable def εR : P₀ prm →ₗ[T prm] Uh prm where
  toFun x := εF (Uh prm) (LinearMap.rTensor _ fstL x)
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    induction x using TensorProduct.inductionOn with
    | tmul a u =>
      simp only [smul_tmul', LinearMap.rTensor_tmul, εF_tmul, RingHom.id_apply, T_smul_Uh]
      change (r * a).fst • u = r.fst • a.fst • u
      rw [fst_mul, mul_smul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- The inclusion `ι : U → P₁`, `m ↦ e₀ ⊗ (0, m) ⊗ [h⁻¹]` (left `R`-linear). -/
noncomputable def ιR : Uh prm →ₗ[T prm] P₁ prm where
  toFun m := Pi.single 0 ((inr (m : M prm) : T prm) ⊗ₜ πU prm 1)
  map_add' m m' := by
    rw [← Pi.single_add, Submodule.coe_add, inr_add, add_tmul]
  map_smul' r m := by
    rw [RingHom.id_apply, ← Pi.single_smul, smul_tmul', smul_eq_mul, mul_inr, T_smul_Uh,
      Submodule.coe_smul]

theorem ιR_eq (m : Uh prm) :
    ιR m = LinearMap.piMap (fun _ => LinearMap.rTensor _ inrL) (ι' (πU prm) (m : M prm)) := by
  funext i
  by_cases h : i = 0
  · subst h; simp [ιR, ι', inrL]
  · simp [ιR, ι', h]

/-! ### Exactness -/

theorem ιR_injective : Function.Injective (ιR (prm := prm)) := by
  refine (injective_iff_map_eq_zero ιR).mpr fun m hm => ?_
  have h0 : (inr (m : M prm) : T prm) ⊗ₜ[ℚ] πU prm 1 = 0 := by
    simpa [ιR] using congrFun hm 0
  have h1 : ι' (πU prm) (m : M prm) = 0 := by
    have := congrArg (LinearMap.rTensor _ (sndL (prm := prm))) h0
    simp only [LinearMap.rTensor_tmul, map_zero] at this
    simp only [ι']
    rw [show sndL (inr (m : M prm)) = (m : M prm) from rfl] at this
    rw [this, Pi.single_zero]
  exact Subtype.ext (ι'_injective (πU prm) πU_one_ne_zero h1)

theorem exact_ιR_dR : Function.Exact (ιR (prm := prm)) dR := by
  intro t
  constructor
  · intro ht
    change dRq t = 0 at ht
    have hF : dF (Uh prm) (LinearMap.piMap (fun _ => LinearMap.rTensor _ fstL) t) = 0 := by
      rw [← fst_dRq, ht, map_zero]
    have hF0 := dF_injective (Uh prm) (hF.trans (map_zero _).symm)
    have hM : dU (ρM prm) (Uh prm) (LinearMap.piMap (fun _ => LinearMap.rTensor _ sndL) t) = 0 := by
      rw [← snd_dRq, ht, map_zero]
    obtain ⟨m, hm, hmt⟩ := ker_dU hρM (πU prm) hπU exact_πU πU_surjective hM
    refine ⟨⟨m, hm⟩, ?_⟩
    rw [ιR_eq, ← split₁ t, hF0, map_zero, zero_add, ← hmt]
  · rintro ⟨m, rfl⟩
    change dRq (ιR m) = 0
    rw [ιR_eq, dRq_inr, dU_ι' (πU prm) hπU exact_πU m.property, map_zero]

theorem exact_dR_εR : Function.Exact (dR (prm := prm)) εR := by
  intro x
  constructor
  · intro hx
    change εF (Uh prm) (LinearMap.rTensor _ fstL x) = 0 at hx
    obtain ⟨a, ha⟩ := (exact_dF_εF (Uh prm) _).mp hx
    obtain ⟨b, hb⟩ := dU_surjective hρM (πU prm) hπU exact_πU πU_surjective ρM_hW_surjective
      (LinearMap.rTensor _ sndL x)
    refine ⟨LinearMap.piMap (fun _ => LinearMap.rTensor _ inlL) a +
      LinearMap.piMap (fun _ => LinearMap.rTensor _ inrL) b, ?_⟩
    change dRq _ = x
    rw [map_add, dRq_inl, dRq_inr, ha, hb, split]
  · rintro ⟨t, rfl⟩
    change εF (Uh prm) (LinearMap.rTensor _ fstL (dRq t)) = 0
    rw [fst_dRq]
    exact (exact_dF_εF (Uh prm) _).mpr ⟨_, rfl⟩

theorem εR_surjective : Function.Surjective (εR (prm := prm)) := fun u =>
  ⟨1 ⊗ₜ u, by change εF (Uh prm) (fstL (1 : T prm) ⊗ₜ u) = u; simp [fstL]⟩

/-! ### Flatness -/

theorem isFlat_P₀ : IsFlat (T prm) (P₀ prm) := by
  exact @isFlat_of_projective (T prm) _ (P₀ prm) _ _ _

theorem isFlat_P₁ : IsFlat (T prm) (P₁ prm) := by
  exact @isFlat_of_projective (T prm) _ (P₁ prm) _ _ _

/-- `x₁₁ ↦ 0` under `ψ3 0 : W → ℚ`. -/
theorem ψ3_hW : ψ3 0 hW = 0 := by
  rw [ψ3_toW, h3_gen]; rfl

/-- **`U` is not flat**: the relation `(0, [h⁻¹]) · [h⁻¹] = 0` is not trivial. -/
theorem not_isFlat_Uh : ¬ IsFlat (T prm) (Uh prm) := by
  intro hflat
  set j₀ : M prm := mk (hD prm)⁻¹
  have hrel : ∑ i : Fin 1, (fun _ => (inr j₀ : T prm)) i • (fun _ => πU prm 1) i = 0 := by
    simp [T_smul_Uh]
  obtain ⟨k, a, y, hxa, ha⟩ := hflat hrel
  -- `toW (a j).fst ∈ h W`
  have hw : ∀ j, ∃ w, toW (a 0 j).fst = hW * w := fun j => by
    have h := ha j
    simp only [Fin.sum_univ_one, inr_mul] at h
    have h' : op (a 0 j).fst • j₀ = 0 := by
      have := congrArg snd h; simpa using this
    rw [op_smul_mk] at h'
    obtain ⟨w, hw⟩ := mk_eq_zero.mp h'
    refine ⟨w, prm.injective ?_⟩
    rw [map_mul, j_hW, hw, ← mul_assoc, mul_inv_cancel₀ hD_ne_zero, one_mul]; rfl
  choose w hw using hw
  choose v hv using fun j => πU_surjective (prm := prm) (y j)
  have h1 : πU prm 1 = πU prm (∑ j, hW * w j * v j) := by
    refine (hxa 0).trans ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [T_smul_Uh, ← hv j, ← hπU, hw j]
  have h2 : πU prm (1 - ∑ j, hW * w j * v j) = 0 := by rw [map_sub, h1, sub_self]
  obtain ⟨c, hc⟩ := (exact_πU (prm := prm) _).mp h2
  have h3 := congrArg (ψ3 0) hc
  simp only [LinearMap.mulRight_apply, map_mul, ψ3_hW, mul_zero, map_sub, map_one, map_sum,
    zero_mul, Finset.sum_const_zero, sub_zero] at h3
  exact one_ne_zero h3.symm

/-- **`w.gl.dim (A8 ⋉ D/W) = ∞`.** -/
theorem weakGlobalDim_T : weakGlobalDim (T prm) = ⊤ := by
  let P : ModuleCat.{u} (T prm) → Prop := fun X => X = ModuleCat.of (T prm) (Uh prm)
  have hP : TwoStepFlatChain.Chain P := by
    refine ⟨fun X hX => ?_, fun X hX => ?_⟩
    · subst hX; exact not_isFlat_Uh
    · subst hX
      exact ⟨ModuleCat.of (T prm) (Uh prm), ModuleCat.of (T prm) (P₁ prm),
        ModuleCat.of (T prm) (P₀ prm), ιR, dR, εR, isFlat_P₁, isFlat_P₀, ιR_injective,
        exact_ιR_dR, exact_dR_εR, εR_surjective, rfl⟩
  exact hP.weakGlobalDim_eq_top (M := ModuleCat.of (T prm) (Uh prm)) rfl

end R_196.WGD

/-- **DART's `DIM_000005` for `RING_000196`: `∞`.**  The left module `U = ker(· x₁₁ on D/W)`
is not flat and has a two-periodic free resolution `0 → U → (R ⊗_ℚ U)⁸ → R ⊗_ℚ U → U → 0`
(`R_196.WGD.weakGlobalDim_T`). -/
@[dart_ring_fact]
theorem R_196_weakGlobalDim_eq (prm : R_196.Param.{u}) : weakGlobalDim (R_196 prm) = ⊤ :=
  R_196.WGD.weakGlobalDim_T

/-- **DART's `DIM_000004` (left) for `RING_000196`: `∞`**, as `w.gl.dim ≤ l.gl.dim`. -/
@[dart_ring_fact]
theorem R_196_globalDimension_eq (prm : R_196.Param.{u}) :
    globalDimension.{u} (R_196 prm) = ⊤ :=
  top_le_iff.mp ((R_196_weakGlobalDim_eq prm).symm.le.trans (weakGlobalDim_le_globalDimension _))

/-- **DART's `DIM_000004` (right) for `RING_000196`: `∞`**, as `w.gl.dim ≤ r.gl.dim`. -/
@[dart_ring_fact]
theorem R_196_globalDimension_op_eq (prm : R_196.Param.{u}) :
    globalDimension.{u} (R_196 prm)ᵐᵒᵖ = ⊤ :=
  top_le_iff.mp ((R_196_weakGlobalDim_eq prm).symm.le.trans
    (weakGlobalDim_le_globalDimension_op _))

end DartLean
