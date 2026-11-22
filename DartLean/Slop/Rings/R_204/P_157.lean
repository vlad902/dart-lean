module

public import DartLean.Slop.Matrix.MatrixTwoConnected
public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_169.Structure
public import DartLean.Slop.Rings.R_204.Def

/-! # `R_204` and `P_157`

Namespace `R_204`: specialisations `g1`/`g2`/`pt` of `D_169 → ℚ[t]`, `eval_g1`/`eval_g2`, `key`;
`not_P_157_left_matrix_R_169`.
-/

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_204

open R_169

/-- Specialisation `D → ℚ[t]`: `x₀ ↦ t`, `x₁ ↦ β`, everything else `↦ 0`. -/
noncomputable def g1 (β : ℚ) : VarD169 → Polynomial ℚ
  | .x i => if i = 0 then Polynomial.X else if i = 1 then Polynomial.C β else 0
  | _ => 0

/-- Specialisation `D → ℚ[t]`: `x₀ ↦ β⁻¹`, `x₁ ↦ β`, `x₂ ↦ t`, everything else `↦ 0`. -/
noncomputable def g2 (β : ℚ) : VarD169 → Polynomial ℚ
  | .x i => if i = 0 then Polynomial.C β⁻¹ else if i = 1 then Polynomial.C β else
      if i = 2 then Polynomial.X else 0
  | _ => 0

/-- The point `x₀ = β⁻¹`, `x₁ = β`, everything else `0`. -/
noncomputable def pt (β : ℚ) : VarD169 → ℚ
  | .x i => if i = 0 then β⁻¹ else if i = 1 then β else 0
  | _ => 0

theorem eval_g1 (β : ℚ) (P : D_169) :
    (aeval (g1 β) P).eval β⁻¹ = MvPolynomial.eval (pt β) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]
    congr 1
    cases v with
    | x i =>
      by_cases h0 : i = 0
      · simp [g1, pt, h0]
      · by_cases h1 : i = 1 <;> simp [g1, pt, h0, h1]
    | y i => simp [g1, pt]
    | u => simp [g1, pt]

theorem eval_g2 (β : ℚ) (P : D_169) :
    (aeval (g2 β) P).eval 0 = MvPolynomial.eval (pt β) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, Polynomial.eval_mul, hp, aeval_X, eval_X]
    congr 1
    cases v with
    | x i =>
      by_cases h0 : i = 0
      · simp [g2, pt, h0]
      · by_cases h1 : i = 1
        · simp [g2, pt, h1]
        · by_cases h2 : i = 2 <;> simp [g2, pt, h0, h1, h2]
    | y i => simp [g2, pt]
    | u => simp [g2, pt]

/-- The contradiction after applying `F`: if `U ∈ M₂(D)` has constant determinant `λ` and
`(x₁x₂, q) = U (x₂, q)` (`q = x₀x₁ - 1`), then `U₀₀(β⁻¹, β, 0) = λ` and `= β` for every `β ≠ 0`. -/
theorem key {U00 U01 U10 U11 : D_169} {lam : ℚ}
    (hdet : U00 * U11 - U01 * U10 = C lam)
    (E1 : X (.x 1) * X (.x 2) = U00 * X (.x 2) + U01 * (X (.x 0) * X (.x 1) - 1))
    (E2 : (X (.x 0) * X (.x 1) - 1 : D_169) = U10 * X (.x 2) + U11 * (X (.x 0) * X (.x 1) - 1))
    {β : ℚ} (hβ : β ≠ 0) : lam = β := by
  -- first specialisation: `x₂ ↦ 0`, `q ↦ βt - 1 ≠ 0`
  have hq1 : (Polynomial.X * Polynomial.C β - 1 : Polynomial ℚ) ≠ 0 := fun h => by
    have := congrArg (Polynomial.eval 0) h
    simp at this
  have E1a := congrArg (aeval (g1 β)) E1
  have E2a := congrArg (aeval (g1 β)) E2
  have deta := congrArg (aeval (g1 β)) hdet
  simp only [map_mul, map_add, map_sub, map_one, aeval_X, aeval_C] at E1a E2a deta
  simp only [g1, ite_true, show (1 : ℕ) ≠ 0 from one_ne_zero, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, ite_false, mul_zero, zero_add] at E1a E2a deta
  have h01 : aeval (g1 β) U01 = 0 :=
    (mul_eq_zero.mp E1a.symm).resolve_right hq1
  have h11 : aeval (g1 β) U11 = 1 :=
    mul_right_cancel₀ hq1 (by rw [one_mul]; exact E2a.symm)
  rw [h01, h11, zero_mul, sub_zero, mul_one] at deta
  have hA : MvPolynomial.eval (pt β) U00 = lam := by
    rw [← eval_g1, deta]
    simp
  -- second specialisation: `q ↦ 0`, `x₂ ↦ t`
  have E1b := congrArg (aeval (g2 β)) E1
  simp only [map_mul, map_add, map_sub, map_one, aeval_X] at E1b
  simp only [g2, ite_true, show (1 : ℕ) ≠ 0 from one_ne_zero, show (2 : ℕ) ≠ 0 by norm_num,
    show (2 : ℕ) ≠ 1 by norm_num, ite_false] at E1b
  have hq2 : (Polynomial.C β⁻¹ * Polynomial.C β - 1 : Polynomial ℚ) = 0 := by
    rw [← Polynomial.C_mul, inv_mul_cancel₀ hβ, Polynomial.C_1, sub_self]
  rw [hq2, mul_zero, add_zero] at E1b
  have h00 : aeval (g2 β) U00 = Polynomial.C β :=
    (mul_right_cancel₀ Polynomial.X_ne_zero E1b).symm
  have hB : MvPolynomial.eval (pt β) U00 = β := by
    rw [← eval_g2, h00, Polynomial.eval_C]
  rw [← hA, hB]

end R_204

open R_169 R_204 in
/-- **`M₂(R_169)` is not left UGP** (`PROP_000157`); see `not_P_157_left_R_204`. -/
theorem not_P_157_left_matrix_R_169 : ¬ P_157.left (Matrix (Fin 2) (Fin 2) R_169) := by
  intro h
  set b0 : R_169 := π_169 (X (.b 0))
  set b1 : R_169 := π_169 (X (.b 1))
  set b2 : R_169 := π_169 (X (.b 2))
  set q : R_169 := b0 * b1 - 1
  set xm : Matrix (Fin 2) (Fin 2) R_169 := !![b2, 0; q, 0]
  set ym : Matrix (Fin 2) (Fin 2) R_169 := !![b1 * b2, 0; q, 0]
  have hyx : ym = !![b1, 0; 0, 1] * xm := by
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ym]
  have hxy : xm = !![b0, -b2; 0, 1] * ym := by
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [xm, q]
    ring
  have hset : {z | ∃ r : Matrix (Fin 2) (Fin 2) R_169, z = r * ym} =
      {z | ∃ r : Matrix (Fin 2) (Fin 2) R_169, z = r * xm} := by
    ext z
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨r * !![b1, 0; 0, 1], by rw [hyx, mul_assoc]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨r * !![b0, -b2; 0, 1], by rw [hxy, mul_assoc]⟩
  obtain ⟨u, hu, hux⟩ := h ym xm hset
  have hdetu : IsUnit (F u.det) := ((Matrix.isUnit_iff_isUnit_det u).mp hu).map F
  obtain ⟨lam, -, hlam⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hdetu
  rw [Matrix.det_fin_two, map_sub, map_mul, map_mul] at hlam
  have e00 := congrArg F (congrFun (congrFun hux 0) 0)
  have e10 := congrArg F (congrFun (congrFun hux 1) 0)
  simp only [ym, xm, q, b0, b1, b2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, map_add, map_mul, map_sub, map_one, F_b] at e00 e10
  have h1 := key hlam e00 e10 (β := 1) one_ne_zero
  have h2 := key hlam e00 e10 (β := 2) two_ne_zero
  norm_num [h1] at h2

/-- **`RING_000204 = M₂(R_169)` is not left UGP** (`PROP_000157`).  With `q = b₀b₁ - 1`, the
columns `x = (b₂, q)ᵀ`, `y = (b₁b₂, q)ᵀ` (padded by a zero column) generate the same left ideal
(`y = diag(b₁, 1) x`, `x = [[b₀, -b₂], [0, 1]] y`, as `b₂ = b₀(b₁b₂) - q b₂`).  If `y = u x` with
`u` a unit, apply Kerr's `F : R_169 → D` (`det F(u) = λ ∈ ℚ*`) and specialise
(`R_204.key`): `x₂ ↦ 0` forces `F(u)₀₀ ≡ λ`, `q ↦ 0` forces `F(u)₀₀ ≡ x₁`, so at the point
`(β⁻¹, β, 0)` we get `λ = β` for every `β ≠ 0`. -/
@[dart_ring_property]
theorem not_P_157_left_R_204 : ¬ P_157.left R_204 := not_P_157_left_matrix_R_169

/-- **`RING_000204` is not right UGP**, by transposition. -/
@[dart_ring_property]
theorem not_P_157_right_R_204 : ¬ P_157.right R_204 := fun h =>
  not_P_157_left_R_204 ((MatrixTwoConn.left_iff_right (C := R_169) (n := Fin 2) P_157).mpr h)

end DartLean
