module

public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

namespace DartLean.QuatMatrix

open MvPolynomial Matrix

/-! # Quaternionic matrices over a field with an involution

A `2 × 2` matrix over `ℂ` of the shape `[[z, w], [-w̄, z̄]]` is a Hamilton quaternion, and such
matrices are exactly the `A` with `J A = Ā J` for `J = [[0, 1], [-1, 0]]`.  Written that way the
condition makes sense over **any** ring `L` equipped with a ring endomorphism `σ` (playing the
role of `z ↦ z̄`), for any square index type, and for any fixed `J`; and in that generality it is
visibly closed under sums, products, `σ`-fixed scalars, **and inverses** — the last because the
condition is a conjugation identity, not a formula.

`IsQ σ J A` below is that condition.  Over a field `L` with

* `A ≠ 0 → det A ≠ 0` for `2 × 2` quaternionic `A` (which needs the *anisotropy* of the Hermitian
  form `z σz + w σw`),

the `σ`-fixed scalars' quaternionic matrices form a **domain**: this is the elementary half of
Amitsur's theorem that a generic matrix algebra has no zero divisors, and it is what makes
`R_86` (Bergman's ring, `Rings/R_86/Def.lean`) a domain — one specializes the generic `4 × 4`
matrix to a `2 × 2` matrix of *generic quaternions*, an invertible linear change of the 16
indeterminates, so the specialization is injective while its image consists of quaternions.

The anisotropy input is supplied here for `L = ℂ(x_i)`, the rational function field over `ℂ`,
with `σ` = coefficientwise complex conjugation: `z σz + w σw = 0` forces `z = w = 0` because
evaluating at a **real** point turns `f · σf` into `|f|²` and real points are Zariski dense
(`MvPolynomial.funext_set`, the box `(range ((↑) : ℝ → ℂ))^n`).
-/

/-! ### Coefficientwise conjugation on `ℂ[xᵢ]` -/

variable {ι : Type*}

/-- Coefficientwise complex conjugation on `ℂ[xᵢ]`. -/
noncomputable def cq (ι : Type*) : MvPolynomial ι ℂ →+* MvPolynomial ι ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

@[simp] theorem cq_X (v : ι) : cq ι (X v) = X v := by simp [cq]

@[simp] theorem cq_C (z : ℂ) : cq ι (C z) = C (starRingEnd ℂ z) := by simp [cq]

@[simp] theorem cq_smul (c : ℂ) (p : MvPolynomial ι ℂ) :
    cq ι (c • p) = (starRingEnd ℂ c) • cq ι p := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, cq_C, MvPolynomial.smul_eq_C_mul]

theorem cq_injective : Function.Injective (cq ι) :=
  MvPolynomial.map_injective _ (starRingEnd ℂ).injective

/-- Evaluating a conjugated polynomial at a **real** point conjugates the value. -/
theorem eval_real_cq (r : ι → ℝ) (F : MvPolynomial ι ℂ) :
    eval (fun v => (r v : ℂ)) (cq ι F) =
      starRingEnd ℂ (eval (fun v => (r v : ℂ)) F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp]

/-- A complex polynomial vanishing at every real point is zero. -/
theorem eq_zero_of_eval_real (F : MvPolynomial ι ℂ)
    (h : ∀ r : ι → ℝ, eval (fun v => (r v : ℂ)) F = 0) : F = 0 := by
  refine MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) ?_
  intro x hx
  choose r hr using fun v => hx v (Set.mem_univ v)
  have : x = fun v => (r v : ℂ) := funext fun v => (hr v).symm
  subst this
  simpa using h r

/-- **Anisotropy over `ℂ[xᵢ]`**: the Hermitian form `F·σF + G·σG` is definite. -/
theorem aniso_poly {F G : MvPolynomial ι ℂ} (h : F * cq ι F + G * cq ι G = 0) :
    F = 0 ∧ G = 0 := by
  have key : ∀ r : ι → ℝ, eval (fun v => (r v : ℂ)) F = 0 ∧
      eval (fun v => (r v : ℂ)) G = 0 := by
    intro r
    have h' := congrArg (eval fun v => (r v : ℂ)) h
    simp only [map_add, map_mul, eval_real_cq, map_zero] at h'
    rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add] at h'
    have h'' : Complex.normSq (eval (fun v => (r v : ℂ)) F) +
        Complex.normSq (eval (fun v => (r v : ℂ)) G) = 0 := by
      exact_mod_cast h'
    constructor
    · rw [← Complex.normSq_eq_zero]
      nlinarith [Complex.normSq_nonneg (eval (fun v => (r v : ℂ)) F),
        Complex.normSq_nonneg (eval (fun v => (r v : ℂ)) G)]
    · rw [← Complex.normSq_eq_zero]
      nlinarith [Complex.normSq_nonneg (eval (fun v => (r v : ℂ)) F),
        Complex.normSq_nonneg (eval (fun v => (r v : ℂ)) G)]
  exact ⟨eq_zero_of_eval_real F fun r => (key r).1, eq_zero_of_eval_real G fun r => (key r).2⟩

/-! ### Conjugation on the rational function field `ℂ(xᵢ)` -/

/-- `ℂ(xᵢ)`. -/
abbrev FracC (ι : Type*) : Type _ := FractionRing (MvPolynomial ι ℂ)

theorem cqFrac_aux_injective :
    Function.Injective
      ((algebraMap (MvPolynomial ι ℂ) (FracC ι)).comp (cq ι)) :=
  (IsFractionRing.injective _ _).comp cq_injective

/-- Coefficientwise complex conjugation on `ℂ(xᵢ)`. -/
noncomputable def cqF (ι : Type*) : FracC ι →+* FracC ι :=
  IsFractionRing.lift (cqFrac_aux_injective (ι := ι))

@[simp] theorem cqF_algebraMap (p : MvPolynomial ι ℂ) :
    cqF ι (algebraMap _ _ p) = algebraMap _ _ (cq ι p) :=
  IsFractionRing.lift_algebraMap _ _

/-- **Anisotropy over `ℂ(xᵢ)`**. -/
theorem aniso_frac {z w : FracC ι} (h : z * cqF ι z + w * cqF ι w = 0) :
    z = 0 ∧ w = 0 := by
  obtain ⟨p, d, hd, hz⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ) z
  obtain ⟨q, e, he, hw⟩ := IsFractionRing.div_surjective (A := MvPolynomial ι ℂ) w
  have hd0 : algebraMap (MvPolynomial ι ℂ) (FracC ι) d ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial ι ℂ)
      (K := FracC ι) hd
  have he0 : algebraMap (MvPolynomial ι ℂ) (FracC ι) e ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (R := MvPolynomial ι ℂ)
      (K := FracC ι) he
  -- common denominator `d * e`
  have hzn : z * algebraMap _ (FracC ι) (d * e) = algebraMap _ _ (p * e) := by
    rw [← hz]; field_simp; simp only [map_mul]; ring
  have hwn : w * algebraMap _ (FracC ι) (d * e) = algebraMap _ _ (q * d) := by
    rw [← hw]; field_simp; simp only [map_mul]; ring
  have hde : algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e) ≠ 0 := by
    simp only [map_mul]
    exact mul_ne_zero hd0 he0
  have hnum : (p * e) * cq ι (p * e) + (q * d) * cq ι (q * d) = 0 := by
    have hmul := congrArg
      (· * (algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e) *
        cqF ι (algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e)))) h
    simp only [zero_mul] at hmul
    have expand : (z * cqF ι z + w * cqF ι w) *
          (algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e) *
            cqF ι (algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e)))
        = (z * algebraMap _ (FracC ι) (d * e)) *
            (cqF ι (z * algebraMap _ (FracC ι) (d * e)))
          + (w * algebraMap _ (FracC ι) (d * e)) *
            (cqF ι (w * algebraMap _ (FracC ι) (d * e))) := by
      simp only [map_mul]; ring
    rw [expand, hzn, hwn] at hmul
    rw [cqF_algebraMap, cqF_algebraMap, ← map_mul, ← map_mul, ← map_add] at hmul
    exact (IsFractionRing.injective (MvPolynomial ι ℂ) (FracC ι))
      (hmul.trans (map_zero (algebraMap (MvPolynomial ι ℂ) (FracC ι))).symm)
  obtain ⟨h1, h2⟩ := aniso_poly hnum
  refine ⟨?_, ?_⟩
  · have hz0 : z * algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e) = 0 := by
      rw [hzn, h1, map_zero]
    exact (mul_eq_zero.1 hz0).resolve_right hde
  · have hw0 : w * algebraMap (MvPolynomial ι ℂ) (FracC ι) (d * e) = 0 := by
      rw [hwn, h2, map_zero]
    exact (mul_eq_zero.1 hw0).resolve_right hde

/-! ### Quaternionic matrices -/

section IsQ

variable {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]

/-- `A` is **quaternionic** for the conjugation `σ` and the "structure matrix" `J`:
`J A = σ(A) J`.  For `J = [[0,1],[-1,0]]` over `ℂ` with `σ` complex conjugation this says exactly
that `A = [[z, w], [-w̄, z̄]]`, i.e. that `A` is a Hamilton quaternion. -/
def IsQ (σ : L →+* L) (J : Matrix n n L) (A : Matrix n n L) : Prop :=
  J * A = A.map σ * J

variable {σ : L →+* L} {J : Matrix n n L}

theorem isQ_one : IsQ σ J 1 := by
  simp [IsQ, Matrix.map_one σ (map_zero σ) (map_one σ)]

omit [DecidableEq n] in
theorem isQ_zero : IsQ σ J 0 := by
  simp [IsQ, Matrix.map_zero σ (map_zero σ)]

omit [DecidableEq n] in
theorem IsQ.add {A B : Matrix n n L} (hA : IsQ σ J A) (hB : IsQ σ J B) : IsQ σ J (A + B) := by
  have hmap : (A + B).map σ = A.map σ + B.map σ := Matrix.map_add σ (map_add σ) A B
  simp only [IsQ] at hA hB ⊢
  rw [Matrix.mul_add, hA, hB, hmap, Matrix.add_mul]

omit [DecidableEq n] in
theorem IsQ.mul {A B : Matrix n n L} (hA : IsQ σ J A) (hB : IsQ σ J B) : IsQ σ J (A * B) := by
  have hmap : (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := σ)
  simp only [IsQ] at hA hB ⊢
  rw [hmap, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc]

omit [DecidableEq n] in
theorem IsQ.smul {A : Matrix n n L} (hA : IsQ σ J A) {c : L} (hc : σ c = c) :
    IsQ σ J (c • A) := by
  have hmap : (c • A).map σ = c • A.map σ := by
    ext i j; simp [hc]
  simp only [IsQ] at hA ⊢
  rw [hmap, mul_smul_comm, smul_mul_assoc, hA]

theorem isQ_smul_one (c : L) (hc : σ c = c) : IsQ σ J (c • (1 : Matrix n n L)) :=
  isQ_one.smul hc

omit [DecidableEq n] in
/-- Push a quaternionic matrix along a ring hom intertwining the two conjugations. -/
theorem IsQ.map {L' : Type*} [CommRing L'] {σ' : L' →+* L'} (κ : L →+* L')
    (hκ : ∀ x, κ (σ x) = σ' (κ x)) {A : Matrix n n L} (h : IsQ σ J A) :
    IsQ σ' (J.map κ) (A.map κ) := by
  have h1 : (J * A).map κ = J.map κ * A.map κ := Matrix.map_mul (f := κ)
  have h2 : (A.map σ * J).map κ = (A.map κ).map σ' * J.map κ := by
    rw [Matrix.map_mul (f := κ)]
    congr 1
    ext i j
    simp [hκ]
  simp only [IsQ] at h ⊢
  rw [← h1, h, h2]

end IsQ

section IsQInv

variable {L : Type*} [Field L] {n : Type*} [Fintype n] [DecidableEq n]
variable {σ : L →+* L} {J : Matrix n n L}

theorem IsQ.inv {A : Matrix n n L} (hA : IsQ σ J A) (hdet : IsUnit A.det) : IsQ σ J A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmapinv : (A.map σ) * (A⁻¹.map σ) = 1 := by
    rw [← Matrix.map_mul (f := σ), hAA, Matrix.map_one σ (map_zero σ) (map_one σ)]
  have hmapinv' : (A⁻¹.map σ) * (A.map σ) = 1 := by
    rw [← Matrix.map_mul (f := σ), hA'A, Matrix.map_one σ (map_zero σ) (map_one σ)]
  -- from `J A = Aσ J`, multiply left by `(Aσ)⁻¹ = A⁻¹σ` and right by `A⁻¹`
  calc J * A⁻¹ = (A⁻¹.map σ * A.map σ) * (J * A⁻¹) := by rw [hmapinv', Matrix.one_mul]
    _ = A⁻¹.map σ * ((A.map σ * J) * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹.map σ * ((J * A) * A⁻¹) := by rw [hA]
    _ = A⁻¹.map σ * J := by rw [Matrix.mul_assoc, hAA, Matrix.mul_one]

end IsQInv

/-! ### The `2 × 2` structure matrix, and the determinant -/

section TwoByTwo

variable {L : Type*} [CommRing L] (σ : L →+* L)

/-- `J = [[0, 1], [-1, 0]]`. -/
def J2 (L : Type*) [CommRing L] : Matrix (Fin 2) (Fin 2) L := !![0, 1; -1, 0]

variable {σ}

theorem isQ2_entries {A : Matrix (Fin 2) (Fin 2) L} (h : IsQ σ (J2 L) A) :
    A 1 0 = -σ (A 0 1) ∧ A 1 1 = σ (A 0 0) := by
  constructor
  · have := congrFun (congrFun h 0) 0
    simpa [J2, Matrix.mul_apply, Fin.sum_univ_two] using this
  · have := congrFun (congrFun h 0) 1
    simpa [J2, Matrix.mul_apply, Fin.sum_univ_two] using this

theorem isQ2_det {A : Matrix (Fin 2) (Fin 2) L} (h : IsQ σ (J2 L) A) :
    A.det = A 0 0 * σ (A 0 0) + A 0 1 * σ (A 0 1) := by
  obtain ⟨h1, h2⟩ := isQ2_entries h
  rw [Matrix.det_fin_two, h1, h2]
  ring

theorem isQ2_eq_zero {A : Matrix (Fin 2) (Fin 2) L} (h : IsQ σ (J2 L) A)
    (h0 : A 0 0 = 0) (h1 : A 0 1 = 0) : A = 0 := by
  obtain ⟨e1, e2⟩ := isQ2_entries h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0, h1, e1, e2]

end TwoByTwo

/-! ### `4 × 4` blocks -/

section Blocks

variable {L : Type*} [CommRing L] {σ : L →+* L}

/-- The `4 × 4` structure matrix `diag(J, J)`, for the `Fin 2 ⊕ Fin 2` blocking. -/
def J4 (L : Type*) [CommRing L] : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) L :=
  Matrix.fromBlocks (J2 L) 0 0 (J2 L)

variable {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) L}

theorem IsQ.toBlocks₁₁ (h : IsQ σ (J4 L) M) : IsQ σ (J2 L) M.toBlocks₁₁ := by
  ext a b
  have := congrFun (congrFun h (Sum.inl a)) (Sum.inl b)
  simpa [J4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.toBlocks₁₁] using this

theorem IsQ.toBlocks₁₂ (h : IsQ σ (J4 L) M) : IsQ σ (J2 L) M.toBlocks₁₂ := by
  ext a b
  have := congrFun (congrFun h (Sum.inl a)) (Sum.inr b)
  simpa [J4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.toBlocks₁₂] using this

theorem IsQ.toBlocks₂₁ (h : IsQ σ (J4 L) M) : IsQ σ (J2 L) M.toBlocks₂₁ := by
  ext a b
  have := congrFun (congrFun h (Sum.inr a)) (Sum.inl b)
  simpa [J4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.toBlocks₂₁] using this

theorem IsQ.toBlocks₂₂ (h : IsQ σ (J4 L) M) : IsQ σ (J2 L) M.toBlocks₂₂ := by
  ext a b
  have := congrFun (congrFun h (Sum.inr a)) (Sum.inr b)
  simpa [J4, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two, Matrix.toBlocks₂₂] using this

end Blocks

end DartLean.QuatMatrix
