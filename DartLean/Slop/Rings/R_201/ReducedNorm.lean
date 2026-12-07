module

public import Mathlib.LinearAlgebra.Matrix.SchurComplement

public import DartLean.Slop.Matrix.QuatMatrix
public import DartLean.Slop.Matrix.QuaternionMatrixSubsets

@[expose] public section

namespace DartLean.R201Quat

open Polynomial Matrix QuatMatrix QuatMatSub

/-! # The reduced norm on `M₂(ℍ[X][Y])`

Write a quaternion as `q = z + w j` with `z = re + imI i`, `w = imJ + imK i ∈ ℂ`. Then
`ρ₀ q = [[z, w], [-w̄, z̄]]` is the standard faithful representation `ℍ ↪ M₂(ℂ)` (`rho0`).
Applied coefficientwise it gives an injective ring hom `ρ : ℍ[X][Y] → M₂(ℂ[X][Y])` (`rho`)
whose image is exactly the set of quaternionic matrices `J N = N̄ J` (`exists_rho_of_isQ`), and
replacing the entries of a `2 × 2` matrix by these blocks gives `ρ₂ : M₂(ℍ[X][Y]) → M₄(ℂ[X][Y])`
(`blockHom rho`). The **reduced norm** of `A` is `det (ρ₂ A)` (`reducedNorm`).

Main result (`isUnit_iff`): `A` is a unit iff its reduced norm is a positive real constant.
A unit has a unit determinant, hence a nonzero complex constant, and evaluation at `X = Y = 0`
together with nonnegativity of the reduced norm on `M₂(ℍ)` (`det_blockHom_rho0_nonneg`, Schur
complement `n(a) · n(d - c a⁻¹ b)`) makes it a positive real. Conversely the inverse of `ρ₂ A` is
again quaternionic, hence lies in the image of the injective map `ρ₂`. -/

/-! ### `ℍ ↪ M₂(ℂ)` -/

/-- `ℂ ↪ ℍ`, `a + b i ↦ a + b i`. -/
def cH : ℂ →+* Quaternion ℝ where
  toFun z := ⟨z.re, z.im, 0, 0⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp; ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp

/-- The quaternion `j`. -/
def jq : Quaternion ℝ := ⟨0, 0, 1, 0⟩

/-- The standard representation `ℍ → M₂(ℂ)`, `z + w j ↦ [[z, w], [-w̄, z̄]]`. -/
def rho0 : Quaternion ℝ →+* Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩; ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]
  map_one' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_mul' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  map_zero' := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp
  map_add' p q := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp <;> ring

theorem rho0_injective : Function.Injective rho0 := by
  intro p q h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 0) 1
  simp only [rho0, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, of_apply, cons_val',
    cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Complex.mk.injEq] at h0 h1
  ext
  · exact h0.1
  · exact h0.2
  · exact h1.1
  · exact h1.2

theorem det_rho0 (q : Quaternion ℝ) : (rho0 q).det = ((Quaternion.normSq q : ℝ) : ℂ) := by
  rw [Quaternion.normSq_def']
  push_cast
  apply Complex.ext <;> simp [rho0, Matrix.det_fin_two, pow_two] <;> ring

theorem rho0_cH (z : ℂ) : rho0 (cH z) = !![z, 0; 0, starRingEnd ℂ z] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [rho0, cH]

theorem rho0_cH_mul_jq (w : ℂ) : rho0 (cH w * jq) = !![0, w; -starRingEnd ℂ w, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [rho0, cH, jq]

/-! ### The coefficientwise representation `ℍ[X][Y] → M₂(ℂ[X][Y])` -/

/-- Coefficientwise complex conjugation on `ℂ[X][Y]`. -/
noncomputable def cc : ℂ[X][X] →+* ℂ[X][X] := mapRingHom (mapRingHom (starRingEnd ℂ))

theorem coeff_cc (p : ℂ[X][X]) (k l : ℕ) :
    ((cc p).coeff k).coeff l = starRingEnd ℂ ((p.coeff k).coeff l) := by
  simp [cc, coeff_map]

theorem cc_cc (p : ℂ[X][X]) : cc (cc p) = p := by
  ext k l
  simp [coeff_cc]

/-- The coefficientwise representation `ρ : ℍ[X][Y] → M₂(ℂ[X][Y])`. -/
noncomputable def rho : (Quaternion ℝ)[X][X] →+* Matrix (Fin 2) (Fin 2) ℂ[X][X] :=
  polyMatrixHom.comp ((mapRingHom polyMatrixHom).comp (mapRingHom (mapRingHom rho0)))

theorem coeff_rho (q : (Quaternion ℝ)[X][X]) (i j : Fin 2) (k l : ℕ) :
    (((rho q) i j).coeff k).coeff l = rho0 ((q.coeff k).coeff l) i j := by
  simp [rho, coeff_polyMatrixHom, coeff_map]

theorem rho_injective : Function.Injective rho := by
  intro p q h
  refine AddMonoidAlgebra.ext <| Finsupp.ext fun k => AddMonoidAlgebra.ext <| Finsupp.ext fun l => ?_
  apply rho0_injective
  ext i j
  rw [← coeff_rho, ← coeff_rho, h]

theorem rho_ext {M N : Matrix (Fin 2) (Fin 2) ℂ[X][X]}
    (h : ∀ i j k l, ((M i j).coeff k).coeff l = ((N i j).coeff k).coeff l) : M = N := by
  ext i j k l
  exact h i j k l

/-- Every `ρ q` is quaternionic: `J (ρ q) = (ρ q)‾ J`. -/
theorem isQ_rho (q : (Quaternion ℝ)[X][X]) : IsQ cc (J2 ℂ[X][X]) (rho q) := by
  have h10 : rho q 1 0 = -cc (rho q 0 1) := by
    ext k l
    apply Complex.ext <;> simp [coeff_rho, rho0, coeff_cc]
  have h11 : rho q 1 1 = cc (rho q 0 0) := by
    ext k l
    apply Complex.ext <;> simp [coeff_rho, rho0, coeff_cc]
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [J2, Matrix.mul_apply, Fin.sum_univ_two, h10, h11, cc_cc] <;> ring

/-- Complex polynomials as quaternion polynomials. -/
noncomputable def liftC : ℂ[X][X] →+* (Quaternion ℝ)[X][X] := mapRingHom (mapRingHom cH)

theorem rho_lift (z w : ℂ[X][X]) :
    rho (liftC z + liftC w * C (C jq)) = !![z, w; -cc w, cc z] := by
  refine rho_ext fun i j k l => ?_
  rw [coeff_rho, coeff_add, coeff_add, coeff_mul_C, coeff_mul_C]
  simp only [liftC, coe_mapRingHom, coeff_map, map_add, rho0_cH, rho0_cH_mul_jq]
  fin_cases i <;> fin_cases j <;> simp [coeff_cc]

/-- **The image of `ρ`** is the set of quaternionic matrices. -/
theorem exists_rho_of_isQ {N : Matrix (Fin 2) (Fin 2) ℂ[X][X]} (h : IsQ cc (J2 ℂ[X][X]) N) :
    ∃ q, rho q = N := by
  obtain ⟨h1, h2⟩ := isQ2_entries h
  refine ⟨liftC (N 0 0) + liftC (N 0 1) * C (C jq), ?_⟩
  rw [rho_lift, ← h1, ← h2]
  exact (Matrix.eta_fin_two N).symm

/-! ### Blocks: `M₂(R) → M₄(L)` -/

section Block

variable {R L : Type*} [Ring R] [Ring L]

/-- Replace the entries of a `2 × 2` matrix by their `2 × 2` images. -/
def blockHom (f : R →+* Matrix (Fin 2) (Fin 2) L) :
    Matrix (Fin 2) (Fin 2) R →+* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) L where
  toFun A := fromBlocks (f (A 0 0)) (f (A 0 1)) (f (A 1 0)) (f (A 1 1))
  map_one' := by simp [fromBlocks_one]
  map_mul' A B := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, fromBlocks_multiply]
  map_zero' := by simp
  map_add' A B := by simp [fromBlocks_add]

theorem blockHom_apply (f : R →+* Matrix (Fin 2) (Fin 2) L) (A : Matrix (Fin 2) (Fin 2) R) :
    blockHom f A = fromBlocks (f (A 0 0)) (f (A 0 1)) (f (A 1 0)) (f (A 1 1)) := rfl

theorem blockHom_injective {f : R →+* Matrix (Fin 2) (Fin 2) L} (hf : Function.Injective f) :
    Function.Injective (blockHom f) := by
  intro A B h
  rw [blockHom_apply, blockHom_apply, fromBlocks_inj] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  ext i j
  fin_cases i <;> fin_cases j
  · exact hf h1
  · exact hf h2
  · exact hf h3
  · exact hf h4

end Block

/-- **The reduced norm** of `A ∈ M₂(ℍ[X][Y])`: the determinant of its image
`ρ₂ A ∈ M₄(ℂ[X][Y])` under the splitting representation `z + w j ↦ [[z, w], [-w̄, z̄]]`
applied entrywise. -/
noncomputable def reducedNorm (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X][X]) : ℂ[X][X] :=
  (blockHom rho A).det

theorem isQ_blockHom_rho (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X][X]) :
    IsQ cc (J4 ℂ[X][X]) (blockHom rho A) := by
  have h := fun q => (isQ_rho q : _ = _)
  simp only [IsQ, J4, blockHom_apply, fromBlocks_map, fromBlocks_multiply, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]
  rw [h, h, h, h]

/-- Quaternionic matrices are closed under the (nonsingular) inverse over a commutative ring. -/
theorem isQ_inv {L : Type*} [CommRing L] {n : Type*} [Fintype n] [DecidableEq n]
    {σ : L →+* L} {J : Matrix n n L} {A : Matrix n n L} (hA : IsQ σ J A) (hdet : IsUnit A.det) :
    IsQ σ J A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ hdet
  have hA'A : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ hdet
  have hmapinv' : (A⁻¹.map σ) * (A.map σ) = 1 := by
    rw [← Matrix.map_mul (f := σ), hA'A, Matrix.map_one σ (map_zero σ) (map_one σ)]
  calc J * A⁻¹ = (A⁻¹.map σ * A.map σ) * (J * A⁻¹) := by rw [hmapinv', Matrix.one_mul]
    _ = A⁻¹.map σ * ((A.map σ * J) * A⁻¹) := by simp only [Matrix.mul_assoc]
    _ = A⁻¹.map σ * ((J * A) * A⁻¹) := by rw [hA]
    _ = A⁻¹.map σ * J := by rw [Matrix.mul_assoc, hAA, Matrix.mul_one]

/-- **The image of `ρ₂`** is the set of quaternionic `4 × 4` matrices. -/
theorem exists_blockHom_rho_of_isQ {M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ[X][X]}
    (h : IsQ cc (J4 ℂ[X][X]) M) : ∃ A, blockHom rho A = M := by
  obtain ⟨a, ha⟩ := exists_rho_of_isQ h.toBlocks₁₁
  obtain ⟨b, hb⟩ := exists_rho_of_isQ h.toBlocks₁₂
  obtain ⟨c, hc⟩ := exists_rho_of_isQ h.toBlocks₂₁
  obtain ⟨d, hd⟩ := exists_rho_of_isQ h.toBlocks₂₂
  refine ⟨!![a, b; c, d], ?_⟩
  rw [blockHom_apply]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  rw [ha, hb, hc, hd, fromBlocks_toBlocks]

/-! ### Nonnegativity over the constants -/

theorem det_blockHom_rho0_nonneg_of (B : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) (ha : B 0 0 ≠ 0) :
    ∃ r : ℝ, 0 ≤ r ∧ (blockHom rho0 B).det = r := by
  let _ : Invertible (B 0 0) := invertibleOfNonzero ha
  let _ : Invertible (rho0 (B 0 0)) := Invertible.map rho0 (B 0 0)
  refine ⟨Quaternion.normSq (B 0 0) * Quaternion.normSq (B 1 1 - B 1 0 * ⅟(B 0 0) * B 0 1),
    mul_nonneg Quaternion.normSq_nonneg Quaternion.normSq_nonneg, ?_⟩
  rw [blockHom_apply, det_fromBlocks₁₁, ← map_invOf, ← map_mul, ← map_mul, ← map_sub, det_rho0,
    det_rho0]
  push_cast
  simp only [invOf_eq_inv]

/-- The reduced norm of a constant matrix `B ∈ M₂(ℍ)` is a nonnegative real. -/
theorem det_blockHom_rho0_nonneg (B : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ (blockHom rho0 B).det = r := by
  by_cases ha : B 0 0 = 0
  · by_cases hb : B 0 1 = 0
    · refine ⟨0, le_rfl, ?_⟩
      rw [blockHom_apply, ha, hb, map_zero, det_fromBlocks_zero₁₂]
      simp
    · obtain ⟨r, hr, h⟩ := det_blockHom_rho0_nonneg_of (B * !![1, 0; 1, 1])
        (by simpa [Matrix.mul_apply, Fin.sum_univ_two, ha] using hb)
      have hE : (blockHom rho0 !![(1 : Quaternion ℝ), 0; 1, 1]).det = 1 := by
        rw [blockHom_apply]
        simp
      rw [map_mul, det_mul, hE, mul_one] at h
      exact ⟨r, hr, h⟩
  · exact det_blockHom_rho0_nonneg_of B ha

/-! ### Units -/

/-- Constant coefficient `ℂ[X][Y] → ℂ`. -/
noncomputable def evC : ℂ[X][X] →+* ℂ := constantCoeff.comp constantCoeff

/-- Constant coefficient `ℍ[X][Y] → ℍ`. -/
noncomputable def evH : (Quaternion ℝ)[X][X] →+* Quaternion ℝ := constantCoeff.comp constantCoeff

theorem map_rho_evC (q : (Quaternion ℝ)[X][X]) : (rho q).map evC = rho0 (evH q) := by
  ext i j
  simp only [map_apply, evC, evH, RingHom.coe_comp, Function.comp_apply, constantCoeff_apply,
    coeff_rho]

theorem evC_reducedNorm (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X][X]) :
    evC (reducedNorm A) = (blockHom rho0 (A.map evH)).det := by
  rw [reducedNorm, RingHom.map_det, RingHom.mapMatrix_apply, blockHom_apply, blockHom_apply,
    fromBlocks_map]
  simp only [map_apply, map_rho_evC]

/-- **Units of `M₂(ℍ[X][Y])`**: exactly the matrices whose reduced norm is a positive real
constant. -/
theorem isUnit_iff (A : Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X][X]) :
    IsUnit A ↔ ∃ c : ℝ, 0 < c ∧ reducedNorm A = C (C (c : ℂ)) := by
  constructor
  · intro hA
    have hdet : IsUnit (reducedNorm A) :=
      (Matrix.isUnit_iff_isUnit_det _).1 (hA.map (blockHom rho))
    obtain ⟨r, hr, hrA⟩ := Polynomial.isUnit_iff.1 hdet
    obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hr
    obtain ⟨s, hs, hsA⟩ := det_blockHom_rho0_nonneg (A.map evH)
    have hcs : c = s := by
      rw [← hsA, ← evC_reducedNorm, ← hrA]
      simp [evC]
    subst hcs
    refine ⟨s, lt_of_le_of_ne hs fun h0 => ?_, hrA.symm⟩
    rw [← h0] at hc
    simp at hc
  · rintro ⟨c, hc, hA⟩
    have hdet : IsUnit (blockHom rho A).det := by
      change IsUnit (reducedNorm A)
      rw [hA]
      exact isUnit_C.2 (isUnit_C.2 (Complex.ofReal_ne_zero.2 hc.ne').isUnit)
    obtain ⟨B, hB⟩ := exists_blockHom_rho_of_isQ (isQ_inv (isQ_blockHom_rho A) hdet)
    have hinj := blockHom_injective rho_injective
    have h1 : A * B = 1 := hinj (by
      rw [map_mul, map_one, hB, Matrix.mul_nonsing_inv _ hdet])
    have h2 : B * A = 1 := hinj (by
      rw [map_mul, map_one, hB, Matrix.nonsing_inv_mul _ hdet])
    exact ⟨⟨A, B, h1, h2⟩, rfl⟩

end DartLean.R201Quat
