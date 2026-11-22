module

public import DartLean.Slop.Rings.R_196.Basic
public import DartLean.Slop.FreeAlgebra.FreeFieldInvolution

@[expose] public section

/-! # `R_196`: specializations of `W = V ⊔ V` and the opposite member

* **Specializations.** Any `h : A8 →+* S` inverting `X` and `X'` extends uniquely to
  `spec h : W →+* S` (`W` is the universal localization). Three are used to refute identities in
  `W` for the `R_196` negatives:
  - `ψ1 : W → M₂(ℚ)`, `x11 ↦ e11`, `x'11 ↦ [[0,1],[1,0]]` (a noncommutative target);
  - `ψ2 : W → ℚ[T;T⁻¹]`, `X, X' ↦ [[0,1],[T,1]]`, so `x11 ↦ 0`, `y11 ↦ -T⁻¹`, and `A8` lands in
    the polynomials (`ψ2_toW`);
  - `ψ3 t : W → ℚ`, `X, X' ↦ [[t,1],[-1,0]]`, so `x11, x'11 ↦ t`.
* **The opposite member.** The transpose anti-automorphism `σ` of `A8` (`x_ij ↦ x_ji`,
  `x'_ij ↦ x'_ji`) extends to an anti-automorphism `τ` of `W`, and `prm.op` is the member
  `(Dᵐᵒᵖ, op ∘ j ∘ τ)`. Then `(R_196 prm)ᵐᵒᵖ ≃+* R_196 prm.op` (`opEquiv`), so
  `P.right (R_196 prm) ↔ P.left (R_196 prm.op)` (`right_iff_left_op`).
-/

open Matrix

namespace DartLean

universe u

open FreeField R196 TrivSqZeroExt MulOpposite

namespace R_196

/-! ### Specializations -/

section Spec

variable {S : Type*} [Ring S]

/-- The extension of an `X, X'`-inverting `h : A8 →+* S` to `W`. -/
noncomputable def spec (h : A8 →+* S) (hX : IsUnit (Xmat.map h)) (hX' : IsUnit (Xmat'.map h)) :
    W →+* S :=
  UnivLoc.lift h (Units.sigW_inverting h hX hX')

theorem spec_toW (h : A8 →+* S) (hX : IsUnit (Xmat.map h)) (hX' : IsUnit (Xmat'.map h))
    (f : A8) : spec h hX hX' (toW f) = h f :=
  UnivLoc.lift_toLoc _ _ f

/-- `Y = X⁻¹` over `W`. -/
noncomputable def Ymat : Matrix (Fin 2) (Fin 2) W := UnivLoc.invMat SigW Xmat Units.sigW_X

theorem Ymat_map_spec (h : A8 →+* S) (hX : IsUnit (Xmat.map h)) (hX' : IsUnit (Xmat'.map h))
    {B : Matrix (Fin 2) (Fin 2) S} (hB : B * Xmat.map h = 1) :
    Ymat.map (spec h hX hX') = B := by
  have e := (UnivLoc.map_invMat (spec h hX hX') Units.sigW_X).1
  have hc : (spec h hX hX').comp toW = h := UnivLoc.lift_comp_toLoc _ _
  rw [hc] at e
  calc Ymat.map (spec h hX hX') = (B * Xmat.map h) * Ymat.map (spec h hX hX') := by
        rw [hB, one_mul]
    _ = B := by rw [mul_assoc]; exact (congrArg (B * ·) e).trans (mul_one B)

end Spec

theorem Xmat_map_lift {S : Type*} [Ring S] [Algebra ℚ S] (g : Fin 8 → S) :
    Xmat.map (FreeAlgebra.lift ℚ g) = !![g 0, g 1; g 2, g 3] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat]

theorem Xmat'_map_lift {S : Type*} [Ring S] [Algebra ℚ S] (g : Fin 8 → S) :
    Xmat'.map (FreeAlgebra.lift ℚ g) = !![g 4, g 5; g 6, g 7] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat']

/-! #### `ψ1 : W → M₂(ℚ)` -/

/-- Generator images for `ψ1`. -/
def g1 : Fin 8 → Matrix (Fin 2) (Fin 2) ℚ :=
  ![!![1, 0; 0, 0], !![0, 0; 1, 0], !![0, 1; 0, 0], !![0, 0; 0, 1],
    !![0, 1; 1, 0], !![0, 0; 0, 0], !![0, 0; 0, 0], !![1, 0; 0, 1]]

theorem ψ1X_mul : Xmat.map (FreeAlgebra.lift ℚ g1) * Xmat.map (FreeAlgebra.lift ℚ g1) = 1 := by
  rw [Xmat_map_lift]
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [g1, Matrix.mul_apply, Fin.sum_univ_two]

theorem ψ1X'_mul :
    Xmat'.map (FreeAlgebra.lift ℚ g1) * Xmat'.map (FreeAlgebra.lift ℚ g1) = 1 := by
  rw [Xmat'_map_lift]
  ext i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [g1, Matrix.mul_apply, Fin.sum_univ_two]

theorem ψ1_hX : IsUnit (Xmat.map (FreeAlgebra.lift ℚ g1 : A8 →+* Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨⟨_, _, ψ1X_mul, ψ1X_mul⟩, rfl⟩

theorem ψ1_hX' :
    IsUnit (Xmat'.map (FreeAlgebra.lift ℚ g1 : A8 →+* Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨⟨_, _, ψ1X'_mul, ψ1X'_mul⟩, rfl⟩

/-- `ψ1 : W → M₂(ℚ)`. -/
noncomputable def ψ1 : W →+* Matrix (Fin 2) (Fin 2) ℚ :=
  spec (FreeAlgebra.lift ℚ g1 : A8 →+* _) ψ1_hX ψ1_hX'

theorem ψ1_toW_gen (k : Fin 8) : ψ1 (toW (gen k)) = g1 k := by
  rw [ψ1, spec_toW]; simp [gen]

/-! #### `ψ2 : W → ℚ[T;T⁻¹]` -/

/-- Generator images for `ψ2`, as polynomials. -/
noncomputable def g2 : Fin 8 → Polynomial ℚ :=
  ![0, 1, Polynomial.X, 1, 0, 1, Polynomial.X, 1]

/-- `A8 → ℚ[X]`, `X, X' ↦ [[0,1],[X,1]]`. -/
noncomputable def p2 : A8 →+* Polynomial ℚ := (FreeAlgebra.lift ℚ g2 : A8 →+* _)

/-- `A8 → ℚ[T;T⁻¹]`. -/
noncomputable def h2 : A8 →+* LaurentPolynomial ℚ := Polynomial.toLaurent.comp p2

theorem T_neg_one_mul_T_one : (LaurentPolynomial.T (-1) * LaurentPolynomial.T 1 :
    LaurentPolynomial ℚ) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

theorem T_one_mul_T_neg_one : (LaurentPolynomial.T 1 * LaurentPolynomial.T (-1) :
    LaurentPolynomial ℚ) = 1 := by
  rw [← LaurentPolynomial.T_add]; simp

theorem Xmat_map_h2 : Xmat.map h2 = !![0, 1; LaurentPolynomial.T 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat, h2, p2, g2]

theorem Xmat'_map_h2 : Xmat'.map h2 = !![0, 1; LaurentPolynomial.T 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Xmat', h2, p2, g2]

/-- The inverse of `[[0,1],[T,1]]`. -/
noncomputable def B2 : Matrix (Fin 2) (Fin 2) (LaurentPolynomial ℚ) :=
  !![-LaurentPolynomial.T (-1), LaurentPolynomial.T (-1); 1, 0]

theorem B2_mul : B2 * !![0, 1; LaurentPolynomial.T 1, 1] = 1 := by
  rw [B2, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, T_neg_one_mul_T_one,
    neg_add_cancel]

theorem mul_B2 : !![0, 1; LaurentPolynomial.T 1, 1] * B2 = 1 := by
  rw [B2, Matrix.mul_fin_two, Matrix.one_fin_two]
  simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add, mul_neg, neg_zero,
    T_one_mul_T_neg_one, neg_add_cancel]

theorem ψ2_hX : IsUnit (Xmat.map h2) := by
  rw [Xmat_map_h2]; exact ⟨⟨_, _, mul_B2, B2_mul⟩, rfl⟩

theorem ψ2_hX' : IsUnit (Xmat'.map h2) := by
  rw [Xmat'_map_h2]; exact ⟨⟨_, _, mul_B2, B2_mul⟩, rfl⟩

/-- `ψ2 : W → ℚ[T;T⁻¹]`. -/
noncomputable def ψ2 : W →+* LaurentPolynomial ℚ := spec h2 ψ2_hX ψ2_hX'

/-- `ψ2` maps `A8` into the polynomials. -/
theorem ψ2_toW (f : A8) : ψ2 (toW f) = Polynomial.toLaurent (p2 f) := spec_toW _ _ _ f

theorem ψ2_x11 : ψ2 (toW (gen 0)) = 0 := by
  rw [ψ2_toW]; simp [p2, g2, gen]

/-- `ψ2(y11) = -T⁻¹`. -/
theorem ψ2_y11 : ψ2 (Ymat 0 0) = -LaurentPolynomial.T (-1) := by
  have h := congrFun (congrFun (Ymat_map_spec h2 ψ2_hX ψ2_hX'
    (show B2 * Xmat.map h2 = 1 by rw [Xmat_map_h2]; exact B2_mul)) 0) 0
  simpa [B2, ψ2] using h

/-- A nonzero multiple of `T⁻¹` is not a polynomial. -/
theorem toLaurent_ne_C_mul_T_neg_one (p : Polynomial ℚ) {c : ℚ} (hc : c ≠ 0) :
    Polynomial.toLaurent p ≠ LaurentPolynomial.C c * LaurentPolynomial.T (-1) := by
  intro h
  have h1 : Polynomial.toLaurent (Polynomial.X * p) = Polynomial.toLaurent (Polynomial.C c) := by
    rw [map_mul, h, Polynomial.toLaurent_X, Polynomial.toLaurent_C, mul_left_comm,
      T_one_mul_T_neg_one, mul_one]
  have h2 := congrArg (Polynomial.eval 0) (Polynomial.toLaurent_injective h1)
  simp at h2
  exact hc h2.symm

/-! #### `ψ3 t : W → ℚ` -/

/-- Generator images for `ψ3 t`. -/
def g3 (t : ℚ) : Fin 8 → ℚ := ![t, 1, -1, 0, t, 1, -1, 0]

/-- `A8 → ℚ`, `X, X' ↦ [[t,1],[-1,0]]`. -/
noncomputable def h3 (t : ℚ) : A8 →+* ℚ := (FreeAlgebra.lift ℚ (g3 t) : A8 →+* ℚ)

theorem h3_mul (t : ℚ) : !![t, 1; -1, 0] * !![0, -1; 1, t] = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem h3_mul' (t : ℚ) : !![0, -1; 1, t] * !![t, 1; -1, 0] = (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem ψ3_hX (t : ℚ) : IsUnit (Xmat.map (h3 t)) := by
  rw [h3, RingHom.coe_coe, Xmat_map_lift]; exact ⟨⟨_, _, h3_mul t, h3_mul' t⟩, by simp [g3]⟩

theorem ψ3_hX' (t : ℚ) : IsUnit (Xmat'.map (h3 t)) := by
  rw [h3, RingHom.coe_coe, Xmat'_map_lift]; exact ⟨⟨_, _, h3_mul t, h3_mul' t⟩, by simp [g3]⟩

/-- `ψ3 t : W → ℚ`. -/
noncomputable def ψ3 (t : ℚ) : W →+* ℚ := spec (h3 t) (ψ3_hX t) (ψ3_hX' t)

theorem ψ3_toW (t : ℚ) (f : A8) : ψ3 t (toW f) = h3 t f := spec_toW _ _ _ f

theorem h3_gen (t : ℚ) (k : Fin 8) : h3 t (gen k) = g3 t k := by simp [h3, gen]

/-! ### The opposite member -/

/-- The transpose on generator indices: `x12 ↔ x21`, `x'12 ↔ x'21`. -/
def trF : Fin 8 → Fin 8 := ![0, 2, 1, 3, 4, 6, 5, 7]

theorem trF_trF (k : Fin 8) : trF (trF k) = k := by fin_cases k <;> rfl

/-- The transpose anti-automorphism of `A8`, as an algebra hom into `A8ᵐᵒᵖ`. -/
noncomputable def σ : A8 →ₐ[ℚ] A8ᵐᵒᵖ := FreeAlgebra.lift ℚ fun k => op (gen (trF k))

/-- `σ` as a self-map of `A8`. -/
noncomputable def σu (f : A8) : A8 := unop (σ f)

theorem σu_gen (k : Fin 8) : σu (gen k) = gen (trF k) := by simp [σu, σ, gen]

theorem σu_mul (f g : A8) : σu (f * g) = σu g * σu f := by simp [σu]

theorem σu_add (f g : A8) : σu (f + g) = σu f + σu g := by simp [σu]

theorem σu_algebraMap (c : ℚ) : σu (algebraMap ℚ A8 c) = algebraMap ℚ A8 c := by
  simp [σu]

theorem σu_σu (f : A8) : σu (σu f) = f := by
  induction f using FreeAlgebra.induction with
  | grade0 r => rw [σu_algebraMap, σu_algebraMap]
  | grade1 k => rw [σu_gen, σu_gen, trF_trF]
  | mul a b ha hb => rw [σu_mul, σu_mul, ha, hb]
  | add a b ha hb => rw [σu_add, σu_add, ha, hb]

/-- `A8 → Wᵐᵒᵖ`, `f ↦ op (toW (σu f))`. -/
noncomputable def σW : A8 →+* Wᵐᵒᵖ := (RingHom.op toW).comp (σ : A8 →+* A8ᵐᵒᵖ)

theorem σW_apply (f : A8) : σW f = op (toW (σu f)) := rfl

theorem Xmat_map_σW : Xmat.map σW = of fun i j => op ((Xmat.map toW) j i) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σW_apply, Xmat, σu_gen, trF]

theorem Xmat'_map_σW : Xmat'.map σW = of fun i j => op ((Xmat'.map toW) j i) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [σW_apply, Xmat', σu_gen, trF]

/-- The transpose anti-automorphism of `W`, as a ring hom into `Wᵐᵒᵖ`. -/
noncomputable def τ : W →+* Wᵐᵒᵖ :=
  UnivLoc.lift σW (Units.sigW_inverting σW
    (by rw [Xmat_map_σW]; exact isUnit_transpose_op (UnivLoc.isUnit_map_toLoc Units.sigW_X))
    (by rw [Xmat'_map_σW]; exact isUnit_transpose_op (UnivLoc.isUnit_map_toLoc Units.sigW_X')))

/-- `τ` as a self-map of `W`. -/
noncomputable def τu (w : W) : W := unop (τ w)

theorem τu_toW (f : A8) : τu (toW f) = toW (σu f) := by
  simp only [τu, τ, UnivLoc.lift_toLoc, σW_apply, unop_op]

theorem τu_τu (w : W) : τu (τu w) = w := by
  let H : W →+* W := (RingEquiv.opOp W).symm.toRingHom.comp ((RingHom.op τ).comp τ)
  have hH : ∀ w, H w = τu (τu w) := fun _ => rfl
  have : H = RingHom.id W := UnivLoc.hom_ext (RingHom.ext fun f => by
    simp only [RingHom.comp_apply, hH, τu_toW, σu_σu, RingHom.id_apply])
  rw [← hH, this, RingHom.id_apply]

theorem τu_injective : Function.Injective τu := fun a b h => by
  rw [← τu_τu a, h, τu_τu]

/-- **The opposite member** `(Dᵐᵒᵖ, op ∘ j ∘ τ)`. -/
noncomputable def Param.op (prm : R_196.Param.{u}) : R_196.Param.{u} where
  D := prm.Dᵐᵒᵖ
  j := (RingHom.op prm.j).comp τ
  injective := fun _ _ h => τu_injective (prm.injective (op_injective h))

variable {prm : R_196.Param.{u}}

theorem op_j (w : W) : prm.op.j w = op (prm.j (τu w)) := rfl

theorem φ_op (f : A8) : φ prm.op f = op (φ prm (σu f)) := by
  rw [φ_apply, op_j, τu_toW, φ_apply]

theorem Wsub_map_op :
    (Wsub prm).map (opAddEquiv : prm.D ≃+ prm.Dᵐᵒᵖ).toAddMonoidHom = Wsub prm.op := by
  ext x
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨τu w, show op (prm.j (τu (τu w))) = op (prm.j w) by rw [τu_τu]⟩
  · rintro ⟨w, rfl⟩
    exact ⟨prm.j (τu w), ⟨τu w, rfl⟩, rfl⟩

variable (prm) in
/-- `D/W ≃ Dᵐᵒᵖ/Wᵒᵖ`, `[d] ↦ [op d]`. -/
noncomputable def eM : M prm ≃+ M prm.op :=
  QuotientAddGroup.congr (Wsub prm) (Wsub prm.op) opAddEquiv Wsub_map_op

theorem eM_mk (d : prm.D) : eM prm (mk d) = mk (op d) := rfl

theorem eM_smul (f : A8) (m : M prm) : eM prm (f • m) = op (σu f) • eM prm m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  rw [smul_mk, eM_mk, eM_mk]
  change (mk (op (φ prm f * d)) : M prm.op) = mk ((show prm.op.D from op d) * φ prm.op (σu f))
  rw [φ_op, σu_σu, op_mul]; rfl

theorem eM_op_smul (f : A8) (m : M prm) : eM prm (op f • m) = σu f • eM prm m := by
  obtain ⟨d, rfl⟩ := mk_surjective m
  rw [op_smul_mk, eM_mk, eM_mk]
  change (mk (op (d * φ prm f)) : M prm.op) = mk (φ prm.op (σu f) * (show prm.op.D from op d))
  rw [φ_op, σu_σu, op_mul]; rfl

variable (prm) in
/-- **`(R_196 prm)ᵐᵒᵖ ≃+* R_196 prm.op`**: `op (f, [d]) ↦ (σ f, [op d])`. -/
noncomputable def opEquivT : (T prm)ᵐᵒᵖ ≃+* T prm.op where
  toFun x := inl (σu (unop x).fst) + inr (eM prm (unop x).snd)
  invFun y := op (inl (σu y.fst) + inr ((eM prm).symm y.snd))
  left_inv x := by
    apply unop_injective
    apply TrivSqZeroExt.ext <;> simp [σu_σu]
  right_inv y := by
    apply TrivSqZeroExt.ext <;> simp [σu_σu]
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · simp [σu_mul]
    · simp [eM_smul, eM_op_smul, add_comm]
  map_add' x y := by
    apply TrivSqZeroExt.ext <;> simp [σu_add]

variable (prm) in
/-- **`(R_196 prm)ᵐᵒᵖ ≃+* R_196 prm.op`**. -/
noncomputable def opEquiv : (R_196 prm)ᵐᵒᵖ ≃+* R_196 prm.op := opEquivT prm

variable (prm) in
/-- Right-handed properties of `R_196 prm` are left-handed properties of `R_196 prm.op`. -/
theorem right_iff_left_op (P : RingProperty.{u}) : P.right (R_196 prm) ↔ P.left (R_196 prm.op) :=
  ⟨P.well_defined (opEquiv prm), P.well_defined (opEquiv prm).symm⟩


/-! ### Products with the bimodule part -/

theorem mk_sub' {prm : R_196.Param.{u}} (a b : prm.D) : mk (a - b) = mk a - mk b :=
  QuotientAddGroup.mk_sub _ a b


theorem mul_inr_eq {prm : R_196.Param.{u}} (x : T prm) (m : M prm) : x * inr m = inr (x.fst • m) := by
  ext <;> simp

theorem inr_mul_eq {prm : R_196.Param.{u}} (m : M prm) (x : T prm) :
    inr m * x = inr (op x.fst • m) := by
  ext <;> simp

end R_196

end DartLean
