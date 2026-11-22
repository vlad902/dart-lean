module

public import DartLean.Slop.RingProperties.P_155.Def
public import DartLean.Slop.Rings.R_214.Basis

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000214` is not Armendariz (`PROP_000155`)

`v₃ = x₃(x₁ − x₂)` and `v₅ = x₅(x₃ − x₄)` square to zero (`x_{n+1}² = x_n x_{n+1}` twice), so
`(v₃ + v₅ t)(v₃ − v₅ t) = v₃² − v₅² t² = 0`, while `v₃ v₅ = −(x₁ − x₂) x₃ x₄ x₅ ≠ 0`: in the
Heinzer–Lantz basis its coordinates are `−1` at `x₁x₃x₄x₅` and `+1` at `x₂x₃x₄x₅`. -/

namespace R_214

variable (prm : R_214.Param.{u})

theorem v_sq_zero (n : ℕ+) :
    (x_214 prm (n + 2) * (x_214 prm n - x_214 prm (n + 1))) ^ 2 = 0 := by
  have r1 := x_sq prm (n + 1)
  have r0 := x_sq prm n
  have e : n + 1 + 1 = n + 2 := by rw [add_assoc]; rfl
  rw [e] at r1
  linear_combination (x_214 prm n - x_214 prm (n + 1)) ^ 2 * r1
    - x_214 prm (n + 2) * (x_214 prm n - x_214 prm (n + 1)) * r0

theorem v3_mul_v5_ne_zero :
    x_214 prm 3 * (x_214 prm 1 - x_214 prm 2) * (x_214 prm 5 * (x_214 prm 3 - x_214 prm 4)) ≠ 0 := by
  have h : x_214 prm 3 * (x_214 prm 1 - x_214 prm 2) * (x_214 prm 5 * (x_214 prm 3 - x_214 prm 4))
      = π_214 prm (X 3 * (X 5 * (X 1 * (X 3 * 1) - X 1 * (X 4 * 1) - X 2 * (X 3 * 1)
          + X 2 * (X 4 * 1)))) := by
    simp only [map_mul, map_sub, map_add, map_one, x_214]
    ring
  rw [h, Ne, π_eq_zero_iff]
  simp only [map_sub, map_add, Φ_X_mul, Φ_one, T_single]
  have e1 : ins (3 : ℕ+).natPred (ins (5 : ℕ+).natPred (ins (1 : ℕ+).natPred
      (ins (3 : ℕ+).natPred (0, ∅)))) = (1, {1, 2, 4}) := by decide
  have e2 : ins (3 : ℕ+).natPred (ins (5 : ℕ+).natPred (ins (1 : ℕ+).natPred
      (ins (4 : ℕ+).natPred (0, ∅)))) = (1, {2, 3, 4}) := by decide
  have e3 : ins (3 : ℕ+).natPred (ins (5 : ℕ+).natPred (ins (2 : ℕ+).natPred
      (ins (3 : ℕ+).natPred (0, ∅)))) = (1, {1, 2, 4}) := by decide
  have e4 : ins (3 : ℕ+).natPred (ins (5 : ℕ+).natPred (ins (2 : ℕ+).natPred
      (ins (4 : ℕ+).natPred (0, ∅)))) = (0, {1, 2, 3, 4}) := by decide
  rw [e1, e2, e3, e4]
  intro h0
  have := congrArg (fun v => v ((0 : ℕ), ({1, 2, 3, 4} : Finset ℕ))) h0
  simp only [Finsupp.coe_add, Finsupp.coe_sub, Pi.add_apply, Pi.sub_apply, Finsupp.coe_zero,
    Pi.zero_apply] at this
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide),
    Finsupp.single_eq_of_ne (by decide)] at this
  simp at this

end R_214

/-- **`RING_000214` is not Armendariz** (`PROP_000155`). -/
@[dart_ring_property]
theorem not_P_155_R_214 (prm : R_214.Param.{u}) : ¬ P_155 (R_214 prm) := by
  intro h
  set ι := algebraMap (R_214Base prm) (R_214 prm)
  set v3 := x_214 prm 3 * (x_214 prm 1 - x_214 prm 2)
  set v5 := x_214 prm 5 * (x_214 prm 3 - x_214 prm 4)
  have h3 : v3 ^ 2 = 0 := R_214.v_sq_zero prm 1
  have h5 : v5 ^ 2 = 0 := R_214.v_sq_zero prm 3
  set f : Polynomial (R_214 prm) := Polynomial.C (ι v3) + Polynomial.C (ι v5) * Polynomial.X
  set g : Polynomial (R_214 prm) := Polynomial.C (ι v3) - Polynomial.C (ι v5) * Polynomial.X
  have hfg : f * g = 0 := by
    have e : f * g = Polynomial.C (ι (v3 ^ 2)) - Polynomial.C (ι (v5 ^ 2)) * Polynomial.X ^ 2 := by
      simp only [f, g, map_pow]
      ring
    rw [e, h3, h5, map_zero, Polynomial.C_0]
    ring
  have := h f g hfg 0 1
  have hf0 : f.coeff 0 = ι v3 := by simp [f]
  have hg1 : g.coeff 1 = -ι v5 := by simp [g]
  rw [hf0, hg1, mul_neg, neg_eq_zero, ← map_mul] at this
  exact R_214.v3_mul_v5_ne_zero prm (R_214.algebraMap_injective prm (by rw [this, map_zero]))

end DartLean
