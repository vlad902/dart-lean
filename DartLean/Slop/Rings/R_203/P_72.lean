module

public import DartLean.Slop.Products.PiIndicatorBaer
public import DartLean.Slop.Rings.R_203.Def
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

open MvPolynomial MulOpposite

namespace DartLean

namespace R_203

/-- The point `(0, 0, 1)` of the sphere. -/
noncomputable abbrev pt : Fin 3 → ℝ := ![0, 0, 1]

/-- The partial derivatives `∂/∂x`, `∂/∂y` at `(0, 0, 1)` vanish on `(x² + y² + z² − 1)`, as does
evaluation. -/
theorem eval_pderiv_eq_zero {F : MvPolynomial (Fin 3) ℝ} (hF : F ∈ I_202) {i : Fin 3}
    (hi : i ≠ 2) : eval pt (pderiv i F) = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp hF
  rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
  have h1 : eval pt f_202 = 0 := eval_f_202_zero_zero_one
  have h2 : eval pt (pderiv i f_202) = 0 := by
    fin_cases i <;> simp_all [f_202, pderiv_X]
  rw [h1, h2]
  simp

theorem eval_eq_zero {F : MvPolynomial (Fin 3) ℝ} (hF : F ∈ I_202) : eval pt F = 0 := by
  obtain ⟨G, rfl⟩ := Ideal.mem_span_singleton.mp hF
  rw [map_mul, eval_f_202_zero_zero_one, zero_mul]

theorem mul_apply' (M N : R_203) (i j : Fin 3) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]

theorem zero_apply' (i j : Fin 3) : (0 : R_203) i j = 0 := rfl

/-- `A = x E₀₀ + y E₀₁`. -/
noncomputable def A : R_203 := !![π_202 (X 0), π_202 (X 1), 0; 0, 0, 0; 0, 0, 0]

/-- `B = (y, −x, 0)ᵀ` in the first column; `A B = 0`. -/
noncomputable def B : R_203 := !![π_202 (X 1), 0, 0; -π_202 (X 0), 0, 0; 0, 0, 0]

end R_203

open R_203 in
/-- **`RING_000203 = M₃(R_202)` is not right Rickart** (`PROP_000072`).  Let `A = x E₀₀ + y E₀₁`.
If `r(A) = e R` with `e² = e`, then `A e = 0` and `e B = B` for `B = (y, −x, 0)ᵀ E₀`, so
`x e₀₀ + y e₁₀ = 0` and `y e₀₀ − x e₀₁ = y` in `R_202`.  Applying the point derivations `∂/∂x`
and `∂/∂y` at `(0, 0, 1)` gives `e₀₀(p) = 0` and `e₀₀(p) = 1`.  (This is the tangent-bundle
obstruction: `(x, y)` is not locally principal at the north pole.) -/
@[dart_ring_property]
theorem not_P_72_right_R_203 : ¬ P_72.right R_203 := by
  intro h
  obtain ⟨e', he', hspan⟩ :=
    (P_72_left_iff_exists_isIdempotentElem (R := R_203ᵐᵒᵖ)).mp h (op A)
  set e : R_203 := unop e'
  have he : e * e = e := by
    have := congrArg unop he'.eq
    simpa [e] using this
  have hmem : ∀ C : R_203, A * C = 0 ↔ ∃ D : R_203, C = e * D := by
    intro C
    have h1 : op C ∈ leftAnnihilator ({op A} : Set R_203ᵐᵒᵖ) ↔ A * C = 0 := by
      rw [mem_leftAnnihilator_singleton, ← op_mul, op_eq_zero_iff]
    rw [← h1, hspan, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨unop c, by simpa [e] using (congrArg unop hc).symm⟩
    · rintro ⟨D, hD⟩
      exact ⟨op D, by rw [hD]; rfl⟩
  have hAe : A * e = 0 := (hmem e).mpr ⟨1, (mul_one e).symm⟩
  have hAB : A * B = 0 := by
    refine Matrix.ext fun i j => ?_
    rw [mul_apply', zero_apply']
    fin_cases i <;> fin_cases j <;> simp [A, B, mul_comm]
  obtain ⟨D, hD⟩ := (hmem B).mp hAB
  have heB : e * B = B := by rw [hD, ← mul_assoc, he]
  have h1 : π_202 (X 0) * e 0 0 + π_202 (X 1) * e 1 0 = 0 := by
    have := congrFun (congrFun hAe 0) 0
    rw [mul_apply', zero_apply'] at this
    simpa [A] using this
  have h2 : e 0 0 * π_202 (X 1) - e 0 1 * π_202 (X 0) = π_202 (X 1) := by
    have := congrFun (congrFun heB 0) 0
    rw [mul_apply'] at this
    simpa [B, sub_eq_add_neg] using this
  obtain ⟨a, ha⟩ := π_202_surjective (e 0 0)
  obtain ⟨b, hb⟩ := π_202_surjective (e 1 0)
  obtain ⟨c, hc⟩ := π_202_surjective (e 0 1)
  rw [← ha, ← hb, ← map_mul, ← map_mul, ← map_add] at h1
  rw [← ha, ← hc, ← map_mul, ← map_mul, ← map_sub, ← sub_eq_zero, ← map_sub] at h2
  have m1 : X 0 * a + X 1 * b ∈ I_202 := Ideal.Quotient.eq_zero_iff_mem.mp h1
  have m2 : a * X 1 - c * X 0 - X 1 ∈ I_202 := Ideal.Quotient.eq_zero_iff_mem.mp h2
  have d1 := eval_pderiv_eq_zero m1 (i := 0) (by decide)
  have d2 := eval_pderiv_eq_zero m2 (i := 1) (by decide)
  simp [Derivation.leibniz, pderiv_X] at d1 d2
  linarith

end DartLean
