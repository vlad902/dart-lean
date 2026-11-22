module

public import DartLean.Slop.Rings.R_86.Spec
public import DartLean.Slop.Rings.R_86.QuatNormDegree
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

namespace DartLean

open MvPolynomial Matrix

/-! # The polynomial generic-matrix model of `RING_000086`

Put `u = (u_{ab})`, `v = (v_{ab})`, two generic `2 × 2` matrices of fresh indeterminates (we reuse
the indeterminates `x_{(inl a, inl b)}`, `x_{(inl a, inr b)}` of `ℚ[t, x_{ij}]` for them), and
`X(u,v) = [[I - vu, v], [-u, I]]`, with inverse `[[I, -v], [u, I - uv]]`.  The substitution
`x ↦ X(u,v)`, `t ↦ t` inverts `det X`, so it extends to `L = ℚ[t,x][1/det X]`, and turns
`E = X⁻¹ [[I,0],[0,0]] X` into `[[I - vu, v], [u - uvu, uv]]`.  This gives a ring hom

`Θ : R_86 →+* M₂(ℚ[t, u, v])`,  `E₀₀ ↦ 1 - vu`, `E₀₂ ↦ v`, `E₂₀ ↦ u - uvu`, `E₂₂ ↦ uv`

(`Theta`, `Theta_eE`), which is **injective**: the evaluation `u ↦ U₂U₀⁻¹`, `v ↦ U₀V₂`
(`U = X⁻¹`, `V = X`, blockwise) sends each of these four matrices back to `E_{pq}`
(`iotaP_Theta`).  Its image lies in the algebra `A = ℚ⟨u, v, t⟩` of generic matrices.

**Norm and degree.**  After the quaternionic substitution of `Def.lean` (`qsub86`), `u` and `v`
become quaternionic, hence so is everything in `A`, so `det` of a nonzero element of `A` is a
nonzero anisotropic Hermitian form; and a constant such form has constant entries
(`QuatMatrix.totalDegree_eq_zero_of_hermitian`).  Hence `deg86 r := totalDegree (det Θ r)` is
additive on `R_86 ∖ 0` and `deg86 r = 0` forces `r ∈ ℚ` (`eq_ratR_of_deg86_eq_zero`); in
particular the units of `R_86` are exactly `ℚ^×` (`exists_ratR_of_isUnit`). -/

namespace R_86

open R_86.Comp QuatMatrix

/-- `M₂(ℚ[t, x_{ij}])`. -/
abbrev M2P : Type := Matrix (Fin 2) (Fin 2) Poly_86

/-- The indeterminate `t`. -/
noncomputable def tv : Poly_86 := X none

/-- The generic matrix `u`. -/
noncomputable def uM : M2P := fun a b => X (some (Sum.inl a, Sum.inl b))

/-- The generic matrix `v`. -/
noncomputable def vM : M2P := fun a b => X (some (Sum.inl a, Sum.inr b))

/-- `X(u,v) = [[I - vu, v], [-u, I]]`. -/
noncomputable def XU : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) Poly_86 :=
  Matrix.fromBlocks (1 - vM * uM) vM (-uM) 1

/-- `X(u,v)⁻¹ = [[I, -v], [u, I - uv]]`. -/
noncomputable def XUi : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) Poly_86 :=
  Matrix.fromBlocks 1 (-vM) uM (1 - uM * vM)

theorem XUi_mul_XU : XUi * XU = 1 := by
  rw [XUi, XU, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one]
  congr 1 <;> noncomm_ring

theorem XU_inv : XU⁻¹ = XUi := Matrix.inv_eq_left_inv XUi_mul_XU

theorem isUnit_XU_det : IsUnit XU.det :=
  IsUnit.of_mul_eq_one XUi.det (by rw [mul_comm, ← Matrix.det_mul, XUi_mul_XU, Matrix.det_one])

/-- The substitution `t ↦ t`, `x ↦ X(u,v)`. -/
noncomputable def thetaP : Poly_86 →+* Poly_86 :=
  (aeval fun w : Var_86 => match w with
    | none => X none
    | some (i, j) => XU i j : Poly_86 →ₐ[ℚ] Poly_86).toRingHom

theorem XP_86_map_thetaP : XP_86.map thetaP = XU := by
  ext i j; simp [XP_86, thetaP]

theorem isUnit_thetaP_det : IsUnit (thetaP XP_86.det) := by
  rw [RingHom.map_det, show thetaP.mapMatrix XP_86 = XP_86.map thetaP from rfl,
    XP_86_map_thetaP]
  exact isUnit_XU_det

/-- The substitution, on `L = ℚ[t,x][1/det X]`. -/
noncomputable def thetaL : L_86 →+* Poly_86 :=
  IsLocalization.Away.lift XP_86.det isUnit_thetaP_det

@[simp] theorem thetaL_algebraMap (p : Poly_86) :
    thetaL (algebraMap Poly_86 L_86 p) = thetaP p :=
  IsLocalization.Away.lift_eq _ _ p

theorem XL_map_thetaL : XL.map thetaL = XU := by
  rw [← XP_86_map_thetaP]; ext i j; simp [XL]

theorem EL_map_thetaL : EL.map thetaL = XUi * Matrix.fromBlocks 1 0 0 0 * XU := by
  rw [EL, Matrix.map_mul, Matrix.map_mul, ← map_inv_of _ _ XL_isUnit_det, XL_map_thetaL,
    R_86.Comp.fromBlocks_map, XU_inv]

/-- The images of the four blocks `E_{pq}`. -/
noncomputable def gU : Fin 2 → Fin 2 → M2P
  | 0, 0 => 1 - vM * uM
  | 0, 1 => vM
  | 1, 0 => uM - uM * vM * uM
  | 1, 1 => uM * vM

theorem blk_EL_map_thetaL (p q : Fin 2) : blk (EL.map thetaL) p q = gU p q := by
  rw [EL_map_thetaL, XUi, XU, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  fin_cases p <;> fin_cases q
  · simp only [blk, gU, Matrix.toBlocks_fromBlocks₁₁]; noncomm_ring
  · simp only [blk, gU, Matrix.toBlocks_fromBlocks₁₂]; noncomm_ring
  · simp only [blk, gU, Matrix.toBlocks_fromBlocks₂₁]; noncomm_ring
  · simp only [blk, gU, Matrix.toBlocks_fromBlocks₂₂]; noncomm_ring

/-- **`Θ : R_86 →+* M₂(ℚ[t, u, v])`.** -/
noncomputable def Theta : R_86 →+* M2P := thetaL.mapMatrix.comp lift86

theorem Theta_eE (p q : Fin 2) : Theta (eE p q) = gU p q := by
  rw [Theta, RingHom.comp_apply, RingHom.mapMatrix_apply, lift86_eE, ELb_eq_blk, blk_map,
    blk_EL_map_thetaL]

theorem thetaL_tL : thetaL tL = tv := by simp [tL, thetaP, tv]

theorem Theta_tE (p q : Fin 2) : Theta (tE p q) = tv • gU p q := by
  rw [Theta, RingHom.comp_apply, RingHom.mapMatrix_apply, lift86_tE, map_smul_hom, thetaL_tL,
    ELb_eq_blk, blk_map, blk_EL_map_thetaL]

theorem Theta_ratR (r : ℚ) : Theta (ratR r) = algebraMap ℚ M2P r := by
  rw [show ratR r = algebraMap ℚ ↥R_86sub r from rfl]
  exact RingHom.map_rat_algebraMap (R := ↥R_86sub) _ r

/-! ### The algebra `A = ℚ⟨u, v, t⟩` of generic matrices -/

/-- `A = ℚ⟨u, v, t⟩ ⊆ M₂(ℚ[t,u,v])`. -/
noncomputable def A : Subalgebra ℚ M2P := Algebra.adjoin ℚ {uM, vM, tv • (1 : M2P)}

theorem uM_mem : uM ∈ A := Algebra.subset_adjoin (by simp)

theorem vM_mem : vM ∈ A := Algebra.subset_adjoin (by simp)

theorem tv1_mem : tv • (1 : M2P) ∈ A := Algebra.subset_adjoin (by simp)

theorem tv_smul_mem {g : M2P} (hg : g ∈ A) : tv • g ∈ A := by
  have : tv • g = (tv • (1 : M2P)) * g := by rw [smul_mul_assoc, one_mul]
  rw [this]
  exact A.mul_mem tv1_mem hg

theorem gU_mem (p q : Fin 2) : gU p q ∈ A := by
  fin_cases p <;> fin_cases q <;> simp only [gU]
  · exact A.sub_mem A.one_mem (A.mul_mem vM_mem uM_mem)
  · exact vM_mem
  · exact A.sub_mem uM_mem (A.mul_mem (A.mul_mem uM_mem vM_mem) uM_mem)
  · exact A.mul_mem uM_mem vM_mem

theorem Theta_mem (r : R_86) : Theta r ∈ A := by
  induction r using induction86 with
  | gen p q => rw [Theta_eE]; exact gU_mem p q
  | tgen p q => rw [Theta_tE]; exact tv_smul_mem (gU_mem p q)
  | alg r => rw [Theta_ratR]; exact A.algebraMap_mem r
  | add x y hx hy => rw [map_add]; exact A.add_mem hx hy
  | mul x y hx hy => rw [map_mul]; exact A.mul_mem hx hy

/-! ### Injectivity of `Θ` -/

section Inj

/-- A block identity. -/
theorem mul_P0_mul {α : Type*} [Ring α] (B C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) α) :
    B * Matrix.fromBlocks 1 0 0 0 * C =
      Matrix.fromBlocks (B.toBlocks₁₁ * C.toBlocks₁₁) (B.toBlocks₁₁ * C.toBlocks₁₂)
        (B.toBlocks₂₁ * C.toBlocks₁₁) (B.toBlocks₂₁ * C.toBlocks₁₂) := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks C]
  simp [Matrix.fromBlocks_multiply]

theorem mul_toBlocks₁₁ {α : Type*} [Ring α] (B C : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) α) :
    (B * C).toBlocks₁₁ = B.toBlocks₁₁ * C.toBlocks₁₁ + B.toBlocks₁₂ * C.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks B, ← Matrix.fromBlocks_toBlocks C]
  simp [Matrix.fromBlocks_multiply]

/-- `U₀ = (X⁻¹)₀₀`. -/
noncomputable def U0 : Matrix (Fin 2) (Fin 2) K_86 := (X_86⁻¹).toBlocks₁₁
/-- `U₂ = (X⁻¹)₂₀`. -/
noncomputable def U2 : Matrix (Fin 2) (Fin 2) K_86 := (X_86⁻¹).toBlocks₂₁
/-- `V₀ = X₀₀`. -/
noncomputable def V0 : Matrix (Fin 2) (Fin 2) K_86 := X_86.toBlocks₁₁
/-- `V₂ = X₀₂`. -/
noncomputable def V2 : Matrix (Fin 2) (Fin 2) K_86 := X_86.toBlocks₁₂

theorem E_blocks_UV (p q : Fin 2) :
    E_86_blocks p q = (match p, q with
      | 0, 0 => U0 * V0
      | 0, 1 => U0 * V2
      | 1, 0 => U2 * V0
      | 1, 1 => U2 * V2) := by
  rw [E_86_blocks_eq_blk, E_86, P0_86, mul_P0_mul]
  fin_cases p <;> fin_cases q <;> rfl

theorem VU_eq_one : V0 * U0 + V2 * U2 = 1 := by
  have h := congrArg Matrix.toBlocks₁₁ (Matrix.mul_nonsing_inv X_86 X_86_isUnit_det)
  rw [mul_toBlocks₁₁, ← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁] at h
  exact h

theorem isUnit_U0_det : IsUnit U0.det := by
  set d : L_86 := ((XL⁻¹).toBlocks₁₁).det with hd
  have hspec : specL 1 1 (mul_one 1) 0 d = 1 := by
    rw [hd, RingHom.map_det, RingHom.mapMatrix_apply]
    change ((XL⁻¹).map (specL 1 1 (mul_one 1) 0)).toBlocks₁₁.det = 1
    rw [← map_inv_of _ _ XL_isUnit_det, XL_map_specL, inv_one, ← Matrix.fromBlocks_one,
      Matrix.toBlocks_fromBlocks₁₁, Matrix.det_one]
  have hd0 : d ≠ 0 := fun h => by rw [h, map_zero] at hspec; exact zero_ne_one hspec
  have hiota : iota d = U0.det := by
    rw [hd, RingHom.map_det, RingHom.mapMatrix_apply]
    change ((XL⁻¹).map iota).toBlocks₁₁.det = _
    rw [← map_inv_of _ _ XL_isUnit_det, XL_map_iota]
    rfl
  rw [← hiota]
  exact isUnit_iff_ne_zero.2 fun h => hd0 (iota_injective (by rw [h, map_zero]))

/-- `ι(u) = U₂ U₀⁻¹`. -/
noncomputable def uK : Matrix (Fin 2) (Fin 2) K_86 := U2 * U0⁻¹
/-- `ι(v) = U₀ V₂`. -/
noncomputable def vK : Matrix (Fin 2) (Fin 2) K_86 := U0 * V2

/-- The values of `ι` on the indeterminates. -/
noncomputable def iotaVar : Var_86 → K_86
  | none => t_86
  | some (Sum.inl a, Sum.inl b) => uK a b
  | some (Sum.inl a, Sum.inr b) => vK a b
  | some (Sum.inr _, _) => 0

/-- `ι : ℚ[t,u,v] → K`. -/
noncomputable def iotaP : Poly_86 →+* K_86 := eval₂Hom (algebraMap ℚ K_86) iotaVar

theorem iotaP_uM : iotaP.mapMatrix uM = uK := by ext a b; simp [uM, iotaP, iotaVar]

theorem iotaP_vM : iotaP.mapMatrix vM = vK := by ext a b; simp [vM, iotaP, iotaVar]

theorem iotaP_tv : iotaP tv = t_86 := by simp [tv, iotaP, iotaVar]

theorem one_sub_vK_uK : 1 - vK * uK = U0 * V0 := by
  have hU : U0 * U0⁻¹ = 1 := Matrix.mul_nonsing_inv _ isUnit_U0_det
  have hVU : V2 * U2 = 1 - V0 * U0 := by rw [← VU_eq_one]; abel
  calc 1 - vK * uK = 1 - U0 * (V2 * U2) * U0⁻¹ := by simp only [vK, uK, Matrix.mul_assoc]
    _ = 1 - (U0 * U0⁻¹ - U0 * V0 * (U0 * U0⁻¹)) := by rw [hVU]; noncomm_ring
    _ = U0 * V0 := by rw [hU]; noncomm_ring

theorem iotaP_gU (p q : Fin 2) : iotaP.mapMatrix (gU p q) = E_86_blocks p q := by
  have hU' : U0⁻¹ * U0 = 1 := Matrix.nonsing_inv_mul _ isUnit_U0_det
  rw [E_blocks_UV]
  fin_cases p <;> fin_cases q <;> simp only [gU, map_sub, map_one, map_mul, iotaP_uM, iotaP_vM]
  · exact one_sub_vK_uK
  · rfl
  · calc uK - uK * vK * uK = uK * (1 - vK * uK) := by noncomm_ring
      _ = U2 * (U0⁻¹ * U0) * V0 := by rw [one_sub_vK_uK]; simp only [uK, Matrix.mul_assoc]
      _ = U2 * V0 := by rw [hU', Matrix.mul_one]
  · calc uK * vK = U2 * (U0⁻¹ * U0) * V2 := by simp only [uK, vK, Matrix.mul_assoc]
      _ = U2 * V2 := by rw [hU', Matrix.mul_one]

/-- **`ι ∘ Θ = id`** on `R_86`. -/
theorem iotaP_Theta (r : R_86) : iotaP.mapMatrix (Theta r) = val86 r := by
  induction r using induction86 with
  | gen p q => rw [Theta_eE, iotaP_gU, val86_eE]
  | tgen p q =>
      rw [Theta_tE, val86_tE, RingHom.mapMatrix_apply, map_smul_hom, iotaP_tv,
        ← RingHom.mapMatrix_apply, iotaP_gU]
  | alg r => rw [Theta_ratR, RingHom.map_rat_algebraMap, val86_ratR]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | mul x y hx hy => rw [map_mul, map_mul, hx, hy, map_mul]

theorem Theta_injective : Function.Injective Theta := fun x y h =>
  val86_injective (by rw [← iotaP_Theta, ← iotaP_Theta, h])

end Inj

/-! ### Quaternionic norm and the degree -/

section Norm

/-- The quaternionic substitution `ℚ[t,x] → ℂ[t,x]` of `Def.lean`. -/
noncomputable def Qh : Poly_86 →+* PC_86 :=
  (aeval qsub86 : PC_86 →ₐ[ℂ] PC_86).toRingHom.comp (MvPolynomial.map (Rat.castHom ℂ))

theorem Qh_injective : Function.Injective Qh :=
  qsub86_injective.comp (MvPolynomial.map_injective _ (Rat.castHom ℂ).injective)

theorem Qh_X (w : Var_86) : Qh (X w) = qsub86 w := by simp [Qh]

theorem Qh_C (r : ℚ) : Qh (C r) = C (r : ℂ) := by simp [Qh]

theorem aeval_inv_Qh (p : Poly_86) :
    aeval qsubInv86 (Qh p) = MvPolynomial.map (Rat.castHom ℂ) p := by
  have h : (aeval qsubInv86 : PC_86 →ₐ[ℂ] PC_86).comp (aeval qsub86) = AlgHom.id ℂ PC_86 := by
    apply MvPolynomial.algHom_ext
    intro w
    simpa using aeval_qsubInv86_qsub86 w
  have := AlgHom.congr_fun h (MvPolynomial.map (Rat.castHom ℂ) p)
  simpa [Qh] using this

theorem eq_C_of_Qh_eq_C {p : Poly_86} {z : ℂ} (h : Qh p = C z) : p = C (p.coeff 0) := by
  have h1 : MvPolynomial.map (Rat.castHom ℂ) p = C z := by rw [← aeval_inv_Qh, h, aeval_C]; rfl
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have := congrArg (fun q : PC_86 => q.coeff m) h1
    simp only [coeff_map, coeff_C, ite_eq_right_iff.mpr (fun h => absurd h hm)] at this
    exact (map_eq_zero_iff _ (Rat.castHom ℂ).injective).mp this

theorem Q_uM : uM.map Qh = Xq_86.toBlocks₁₁ := Matrix.ext fun a b => by simp [uM, Qh_X]; rfl

theorem Q_vM : vM.map Qh = Xq_86.toBlocks₁₂ := Matrix.ext fun a b => by simp [vM, Qh_X]; rfl

theorem cq_Qh_C (r : ℚ) : cq Var_86 (Qh (C r)) = Qh (C r) := by
  rw [Qh_C, cq_C, map_ratCast]

theorem isQ_of_mem_A {g : M2P} (hg : g ∈ A) : IsQ (cq Var_86) (J2 PC_86) (g.map Qh) := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      rcases hx with rfl | rfl | rfl
      · rw [Q_uM]; exact Xq_86_isQ.toBlocks₁₁
      · rw [Q_vM]; exact Xq_86_isQ.toBlocks₁₂
      · rw [map_smul_hom, Matrix.map_one Qh (map_zero _) (map_one _)]
        refine isQ_smul_one _ ?_
        simp [tv, Qh_X, qsub86]
  | algebraMap r =>
      have : (algebraMap ℚ M2P r).map Qh = Qh (C r) • (1 : Matrix (Fin 2) (Fin 2) PC_86) := by
        rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_map (map_zero _),
          Matrix.smul_one_eq_diagonal]
        rfl
      rw [this]
      exact isQ_smul_one _ (cq_Qh_C r)
  | add x y _ _ hx hy => rw [Matrix.map_add Qh (map_add Qh)]; exact hx.add hy
  | mul x y _ _ hx hy => rw [Matrix.map_mul (f := Qh)]; exact hx.mul hy

theorem Theta_det_ne_zero {r : R_86} (hr : r ≠ 0) : (Theta r).det ≠ 0 := by
  have hQ := isQ_of_mem_A (Theta_mem r)
  have hM : (Theta r).map Qh ≠ 0 := by
    intro h
    refine hr (Theta_injective ?_)
    rw [map_zero]
    refine Matrix.ext fun i j => ?_
    have := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.zero_apply] at this
    exact Qh_injective (this.trans (map_zero Qh).symm)
  intro hdet
  have h0 : ((Theta r).map Qh).det = 0 := by
    rw [show (Theta r).map Qh = Qh.mapMatrix (Theta r) from rfl, ← RingHom.map_det, hdet,
      map_zero]
  rw [isQ2_det hQ] at h0
  obtain ⟨h1, h2⟩ := aniso_poly h0
  exact hM (isQ2_eq_zero hQ h1 h2)

theorem constantCoeff_scalar {g : M2P} (hg : g ∈ A) :
    ∃ c : ℚ, g.map constantCoeff = algebraMap ℚ _ c := by
  induction hg using Algebra.adjoin_induction with
  | mem x hx =>
      refine ⟨0, ?_⟩
      rcases hx with rfl | rfl | rfl
      · ext a b; simp [uM]
      · ext a b; simp [vM]
      · ext a b; simp [tv, Matrix.one_apply, apply_ite constantCoeff]
  | algebraMap r =>
      exact ⟨r, RingHom.map_rat_algebraMap
        ((constantCoeff : Poly_86 →+* ℚ).mapMatrix : M2P →+* Matrix (Fin 2) (Fin 2) ℚ) r⟩
  | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [Matrix.map_add _ (map_add _), ha, hb, map_add]⟩
  | mul x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a * b, by rw [Matrix.map_mul (f := constantCoeff), ha, hb, map_mul]⟩

/-- **Constant norm forces a scalar.** -/
theorem eq_ratR_of_det_totalDegree_eq_zero {r : R_86} (h : (Theta r).det.totalDegree = 0) :
    ∃ c : ℚ, r = ratR c := by
  set M := (Theta r).map Qh with hMdef
  have hQ : IsQ (cq Var_86) (J2 PC_86) M := isQ_of_mem_A (Theta_mem r)
  have hdetM : M.det = Qh (Theta r).det := by
    rw [hMdef, show (Theta r).map Qh = Qh.mapMatrix (Theta r) from rfl, ← RingHom.map_det]
  have hC := totalDegree_eq_zero_iff_eq_C.mp h
  have hdeg : (M 0 0 * cq Var_86 (M 0 0) + M 0 1 * cq Var_86 (M 0 1)).totalDegree = 0 := by
    rw [← isQ2_det hQ, hdetM, hC, Qh_C, totalDegree_C]
  obtain ⟨h00, h01⟩ := totalDegree_eq_zero_of_hermitian hdeg
  obtain ⟨e10, e11⟩ := isQ2_entries hQ
  have hent : ∀ i j, (M i j).totalDegree = 0 := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · change (M 1 0).totalDegree = 0
      rw [e10, totalDegree_neg]
      exact Nat.le_zero.mp ((totalDegree_cq_le _).trans h01.le)
    · change (M 1 1).totalDegree = 0
      rw [e11]
      exact Nat.le_zero.mp ((totalDegree_cq_le _).trans h00.le)
  have hconst : ∀ i j, Theta r i j = C ((Theta r i j).coeff 0) := fun i j =>
    eq_C_of_Qh_eq_C (totalDegree_eq_zero_iff_eq_C.mp (hent i j))
  obtain ⟨c, hc⟩ := constantCoeff_scalar (Theta_mem r)
  refine ⟨c, Theta_injective ?_⟩
  rw [Theta_ratR]
  ext i j
  rw [hconst i j]
  have := congrFun (congrFun hc i) j
  simp only [Matrix.map_apply, constantCoeff_eq] at this
  rw [this]
  by_cases hij : i = j <;> simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, hij]

/-- The degree `deg86 r = totalDegree (det Θ r)`. -/
noncomputable def deg86 (r : R_86) : ℕ := (Theta r).det.totalDegree

theorem deg86_mul {x y : R_86} (hx : x ≠ 0) (hy : y ≠ 0) :
    x * y ≠ 0 ∧ deg86 (x * y) = deg86 x + deg86 y := by
  have := R_86_isDomain
  refine ⟨mul_ne_zero hx hy, ?_⟩
  rw [deg86, map_mul, Matrix.det_mul,
    totalDegree_mul_of_isDomain (Theta_det_ne_zero hx) (Theta_det_ne_zero hy)]
  rfl

theorem isUnit_of_deg86_eq_zero {x : R_86} (hx : x ≠ 0) (h : deg86 x = 0) : IsUnit x := by
  obtain ⟨c, rfl⟩ := eq_ratR_of_det_totalDegree_eq_zero h
  have hc : c ≠ 0 := fun hc => hx (by rw [hc, ratR_zero])
  refine ⟨⟨ratR c, ratR c⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← ratR_mul, mul_inv_cancel₀ hc, ratR_one]
  · rw [← ratR_mul, inv_mul_cancel₀ hc, ratR_one]

/-- **The units of `R_86` are the nonzero rationals.** -/
theorem exists_ratR_of_isUnit {x : R_86} (hx : IsUnit x) : ∃ c : ℚ, c ≠ 0 ∧ x = ratR c := by
  obtain ⟨u, rfl⟩ := hx
  have hy : (u : R_86) * ↑u⁻¹ = 1 := u.mul_inv
  have hx0 : (u : R_86) ≠ 0 := fun h => by rw [h, zero_mul] at hy; exact zero_ne_one hy
  have hy0 : (↑u⁻¹ : R_86) ≠ 0 := fun h => by rw [h, mul_zero] at hy; exact zero_ne_one hy
  have h1 := (deg86_mul hx0 hy0).2
  rw [hy] at h1
  have h0 : deg86 (1 : R_86) = 0 := by simp [deg86]
  obtain ⟨c, hc⟩ := eq_ratR_of_det_totalDegree_eq_zero (r := (u : R_86)) (by
    change deg86 (u : R_86) = 0; omega)
  exact ⟨c, fun hc0 => hx0 (by rw [hc, hc0, ratR_zero]), hc⟩

end Norm

end R_86

end DartLean
