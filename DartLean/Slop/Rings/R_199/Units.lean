module

public import DartLean.Slop.Matrix.QuatMatrix
public import Mathlib.Algebra.Quaternion

@[expose] public section

namespace DartLean

/-! # Units of `M₂(ℍ[X])` via the complex embedding `ℍ ↪ M₂(ℂ)`

`a + bi + cj + dk ↦ [[a + bi, c + di], [-c + di, a - bi]]` is a ring embedding `ℍ ↪ M₂(ℂ)`;
applied coefficientwise and blockwise it embeds `M₂(ℍ[X])` into `M₄(ℂ[X])` (`Phi`).  Its image
is exactly the set of *quaternionic* matrices `A` with `J A = σ(A) J` (`σ` = coefficientwise
complex conjugation, `J` = block-diagonal `[[0, 1], [-1, 0]]`), a set closed under inverses
(`QuatMatrix.IsQ`).  Hence `x` is a unit of `M₂(ℍ[X])` iff `Phi x` is a unit of `M₄(ℂ[X])`, i.e.
iff `det (Phi x)` (the reduced norm of `x`, up to the embedding) is a nonzero constant. -/

namespace R_199

open Polynomial Matrix QuatMatrix

/-- The matrix of a quaternion. -/
noncomputable def q2cFun (a : Quaternion ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![⟨a.re, a.imI⟩, ⟨a.imJ, a.imK⟩; ⟨-a.imJ, a.imK⟩, ⟨a.re, -a.imI⟩]

/-- `ℍ ↪ M₂(ℂ)`. -/
noncomputable def q2c : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun := q2cFun
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q2cFun] <;> rfl
  map_mul' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [q2cFun, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [q2cFun] <;> rfl
  map_add' a b := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2cFun] <;> ring

theorem q2c_apply (a : Quaternion ℝ) : q2c a = q2cFun a := rfl

theorem q2c_injective : Function.Injective q2c := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have h0 := congrFun (congrFun ha 0) 0
  have h1 := congrFun (congrFun ha 0) 1
  simp only [q2c_apply, q2cFun, Matrix.zero_apply] at h0 h1
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, Complex.ext_iff, Complex.zero_re,
    Complex.zero_im] at h0 h1
  obtain ⟨h0r, h0i⟩ := h0
  obtain ⟨h1r, h1i⟩ := h1
  ext <;> simp [h0r, h0i, h1r, h1i]

/-- Constants: `ℍ → M₂(ℂ) → M₂(ℂ[X])`. -/
noncomputable def cst : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ[X] :=
  (Polynomial.C : ℂ →+* ℂ[X]).mapMatrix.comp q2c

/-- The variable, as the scalar matrix `X · 1`. -/
noncomputable def scX : Matrix (Fin 2) (Fin 2) ℂ[X] := Matrix.scalar (Fin 2) X

theorem commute_scX (M : Matrix (Fin 2) (Fin 2) ℂ[X]) : Commute M scX :=
  (Matrix.scalar_commute X (fun _ => Commute.all _ _) M).symm

/-- `ℍ[X] → M₂(ℂ[X])`, coefficientwise. -/
noncomputable def qPoly : (Quaternion ℝ)[X] →+* Matrix (Fin 2) (Fin 2) ℂ[X] :=
  Polynomial.eval₂RingHom' cst scX fun a => commute_scX (cst a)

theorem qPoly_monomial (n : ℕ) (c : Quaternion ℝ) (a b : Fin 2) :
    qPoly (monomial n c) a b = Polynomial.C (q2c c a b) * X ^ n := by
  change (eval₂ cst scX (monomial n c)) a b = _
  rw [eval₂_monomial, scX, ← map_pow, Matrix.scalar_apply, Matrix.mul_diagonal]
  rfl

theorem coeff_qPoly (p : (Quaternion ℝ)[X]) (a b : Fin 2) (n : ℕ) :
    (qPoly p a b).coeff n = q2c (p.coeff n) a b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Matrix.add_apply, coeff_add, hp, hq, coeff_add, map_add,
      Matrix.add_apply]
  | monomial m c =>
    rw [qPoly_monomial, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : n = m
    · subst h; simp
    · simp [h]

theorem qPoly_injective : Function.Injective qPoly := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun n => q2c_injective (Matrix.ext fun a b => ?_)
  rw [← coeff_qPoly, hp, Matrix.zero_apply, coeff_zero, coeff_zero, map_zero, Matrix.zero_apply]

/-- `M₂(ℍ[X]) ↪ M₄(ℂ[X])` (indices `Fin 2 × Fin 2`). -/
noncomputable def Phi : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] →+*
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ[X] :=
  (Matrix.compRingEquiv (Fin 2) (Fin 2) ℂ[X]).toRingHom.comp qPoly.mapMatrix

theorem Phi_apply (x : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X]) :
    Phi x = Matrix.comp _ _ _ _ _ (x.map qPoly) := rfl

theorem Phi_injective : Function.Injective Phi := by
  intro x y h
  rw [Phi_apply, Phi_apply] at h
  have h' := (Matrix.comp _ _ _ _ ℂ[X]).injective h
  exact Matrix.ext fun i j => qPoly_injective (congrFun (congrFun h' i) j)

/-! ### Quaternionic matrices -/

/-- Coefficientwise complex conjugation. -/
noncomputable def sig : ℂ[X] →+* ℂ[X] := Polynomial.mapRingHom (starRingEnd ℂ)

/-- Block-diagonal `J`. -/
noncomputable def Jb : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ[X] :=
  Matrix.comp _ _ _ _ _ (Matrix.diagonal fun _ => J2 ℂ[X])

theorem isQ_q2c (c : Quaternion ℝ) : IsQ (starRingEnd ℂ) (J2 ℂ) (q2c c) := by
  unfold IsQ
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [J2, q2c_apply, q2cFun, Matrix.mul_apply, Fin.sum_univ_two]

theorem isQ_cst (c : Quaternion ℝ) : IsQ sig (J2 ℂ[X]) (cst c) := by
  have h := (isQ_q2c c).map (Polynomial.C : ℂ →+* ℂ[X]) (σ' := sig) fun z => by simp [sig]
  have hJ : (J2 ℂ).map (Polynomial.C : ℂ →+* ℂ[X]) = J2 ℂ[X] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J2]
  rwa [hJ] at h

theorem isQ_scX : IsQ sig (J2 ℂ[X]) scX := by
  have : scX = (X : ℂ[X]) • (1 : Matrix (Fin 2) (Fin 2) ℂ[X]) := by
    rw [scX, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [this]
  exact isQ_smul_one _ (by simp [sig])

theorem isQ_scX_pow (n : ℕ) : IsQ sig (J2 ℂ[X]) (scX ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isQ_one
  | succ n ih => rw [pow_succ]; exact ih.mul isQ_scX

theorem isQ_qPoly (p : (Quaternion ℝ)[X]) : IsQ sig (J2 ℂ[X]) (qPoly p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n c =>
    have : qPoly (monomial n c) = cst c * scX ^ n := by
      change eval₂ cst scX (monomial n c) = _
      rw [eval₂_monomial]
    rw [this]
    exact (isQ_cst c).mul (isQ_scX_pow n)

/-- A `4 × 4` matrix is quaternionic for `Jb` iff each `2 × 2` block is quaternionic for `J₂`. -/
theorem isQ_comp_iff (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) ℂ[X])) :
    IsQ sig Jb (Matrix.comp _ _ _ _ _ M) ↔ ∀ i j, IsQ sig (J2 ℂ[X]) (M i j) := by
  have hmap : (Matrix.comp _ _ _ _ _ M).map sig =
      Matrix.comp _ _ _ _ _ (M.map fun m => m.map sig) := (Matrix.comp_map_map ℂ[X] M sig).symm
  have hL : Jb * Matrix.comp _ _ _ _ _ M =
      Matrix.comp _ _ _ _ _ ((Matrix.diagonal fun _ => J2 ℂ[X]) * M) :=
    (map_mul (Matrix.compRingEquiv (Fin 2) (Fin 2) ℂ[X]) _ _).symm
  have hR : Matrix.comp _ _ _ _ _ (M.map fun m => m.map sig) * Jb =
      Matrix.comp _ _ _ _ _ ((M.map fun m => m.map sig) * Matrix.diagonal fun _ => J2 ℂ[X]) :=
    (map_mul (Matrix.compRingEquiv (Fin 2) (Fin 2) ℂ[X]) _ _).symm
  unfold IsQ
  rw [hmap, hL, hR, (Matrix.comp _ _ _ _ ℂ[X]).injective.eq_iff]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rwa [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply] at this
  · intro h
    ext1 i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.map_apply]
    exact h i j

theorem isQ_Phi (x : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X]) : IsQ sig Jb (Phi x) := by
  rw [Phi_apply, isQ_comp_iff]
  intro i j
  exact isQ_qPoly (x i j)

/-- The quaternion with complex parts `z`, `w` (so that `q2c` of it is `[[z, w], [-w̄, z̄]]`). -/
def qOf (z w : ℂ) : Quaternion ℝ := ⟨z.re, z.im, w.re, w.im⟩

theorem q2c_qOf (z w : ℂ) : q2c (qOf z w) = !![z, w; -(starRingEnd ℂ) w, (starRingEnd ℂ) z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [q2c_apply, q2cFun, qOf]

/-- Every quaternionic `2 × 2` matrix over `ℂ[X]` comes from `ℍ[X]`. -/
theorem exists_qPoly_eq {Q : Matrix (Fin 2) (Fin 2) ℂ[X]} (hQ : IsQ sig (J2 ℂ[X]) Q) :
    ∃ p, qPoly p = Q := by
  obtain ⟨h10, h11⟩ := isQ2_entries hQ
  set z := Q 0 0
  set w := Q 0 1
  set N := z.natDegree + w.natDegree + 1
  refine ⟨∑ n ∈ Finset.range N, monomial n (qOf (z.coeff n) (w.coeff n)), ?_⟩
  have hcoeff : ∀ n, (∑ k ∈ Finset.range N, monomial k (qOf (z.coeff k) (w.coeff k))).coeff n =
      qOf (z.coeff n) (w.coeff n) := by
    intro n
    rw [finsetSum_coeff]
    simp only [coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with hn
    · rfl
    · have hz : z.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hn; omega)
      have hw : w.coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hn; omega)
      rw [hz, hw]
      rfl
  ext i j n
  rw [coeff_qPoly, hcoeff, q2c_qOf]
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · simp [h10, sig, w]
  · simp [h11, sig, z]

/-- **Quaternionic matrices are inverse-closed** (over a commutative ring, given a unit
determinant). -/
theorem isQ_inv {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    {σ : L →+* L} {J A : Matrix n n L} (hA : IsQ σ J A) (hdet : IsUnit A.det) :
    IsQ σ J A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmapinv' : (A⁻¹.map σ) * (A.map σ) = 1 := by
    rw [← Matrix.map_mul (f := σ), hA'A, Matrix.map_one σ (map_zero σ) (map_one σ)]
  calc J * A⁻¹ = (A⁻¹.map σ * A.map σ) * (J * A⁻¹) := by rw [hmapinv', Matrix.one_mul]
    _ = A⁻¹.map σ * ((A.map σ * J) * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹.map σ * ((J * A) * A⁻¹) := by rw [hA]
    _ = A⁻¹.map σ * J := by rw [Matrix.mul_assoc, hAA, Matrix.mul_one]

/-- Every quaternionic `4 × 4` matrix is in the image of `Phi`. -/
theorem exists_Phi_eq {B : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ[X]} (hB : IsQ sig Jb B) :
    ∃ y, Phi y = B := by
  obtain ⟨M, rfl⟩ := (Matrix.comp (Fin 2) (Fin 2) (Fin 2) (Fin 2) ℂ[X]).surjective B
  have hM := (isQ_comp_iff M).mp hB
  choose p hp using fun i j => exists_qPoly_eq (hM i j)
  refine ⟨Matrix.of p, ?_⟩
  rw [Phi_apply]
  congr 1
  ext1 i j
  exact hp i j

/-- **Units of `M₂(ℍ[X])`**: `x` is a unit iff `Phi x` is a unit of `M₄(ℂ[X])`. -/
theorem isUnit_iff (x : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X]) :
    IsUnit x ↔ IsUnit (Phi x).det := by
  constructor
  · intro hx
    exact (Matrix.isUnit_iff_isUnit_det _).mp (hx.map Phi)
  · intro hdet
    obtain ⟨y, hy⟩ := exists_Phi_eq (isQ_inv (isQ_Phi x) hdet)
    have h1 : x * y = 1 := Phi_injective (by
      rw [map_mul, hy, map_one, Matrix.mul_nonsing_inv _ hdet])
    have h2 : y * x = 1 := Phi_injective (by
      rw [map_mul, hy, map_one, Matrix.nonsing_inv_mul _ hdet])
    exact isUnit_iff_exists.mpr ⟨y, h1, h2⟩

end R_199

end DartLean
