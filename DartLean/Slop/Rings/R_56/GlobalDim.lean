module

public import DartLean.Slop.Rings.R_56.P_66
public import DartLean.Slop.Rings.R_56.TrivSqZeroExtRightGlobalDim

@[expose] public section

/-! # Right global and weak global dimension of `RING_000056`

`R = T(S, D)` with `S = D ⊗_F F(x)` a domain, `D_S` simple and `R` a right PIR (`P_66_right_R_56`).
Every nonzero `c ∈ S` acts on `D` from the left by the nonzero element `γ(c)`, and
`t = 1 ⊗ x - a ⊗ 1` kills `1 ∈ D` from the right (`1 · t = a - a = 0`), so `(w⁻¹ ⊗ 1) t` kills `w`.
The generic `globalDimension_op_trivSqZeroExt_eq_two` and `weakGlobalDim_trivSqZeroExt_eq_two`
then give `r.gl.dim R = 2` and `w.gl.dim R = 2`.
-/

namespace DartLean

universe u

open TensorProduct MulOpposite

namespace R_56

variable (prm : R_56.Param.{u})

theorem op_t_smul_one : op (t prm) • (1 : prm.D) = 0 := by
  simp [t, sub_smul, β_X]

theorem smul_eq_zero_imp (c : S prm) (hc : c ≠ 0) (w : prm.D) (h : c • w = 0) : w = 0 := by
  rw [smul_def] at h
  exact (mul_eq_zero.mp h).resolve_left fun h0 =>
    hc (γ_injective prm (h0.trans (map_zero _).symm))

theorem exists_op_smul_eq_zero (w : prm.D) : ∃ s : S prm, s ≠ 0 ∧ op s • w = 0 := by
  by_cases hw : w = 0
  · exact ⟨1, one_ne_zero, by rw [hw, smul_zero]⟩
  have hmul : op (w⁻¹ ⊗ₜ (1 : RatFunc prm.F) : S prm) • w = 1 := by
    rw [op_tmul_one_smul, mul_inv_cancel₀ hw]
  refine ⟨(w⁻¹ ⊗ₜ (1 : RatFunc prm.F) : S prm) * t prm, ?_, ?_⟩
  · refine mul_ne_zero (fun h0 => ?_) (t_ne_zero prm)
    rw [h0, op_zero, zero_smul] at hmul
    exact zero_ne_one hmul
  · rw [op_mul, mul_smul, hmul, op_t_smul_one]

end R_56

/-- **Weak global dimension of `RING_000056` is `2`.** -/
theorem R_56.weakGlobalDim_eq_two (prm : R_56.Param.{u}) : weakGlobalDim (R_56 prm) = 2 := by
  have : IsPrincipalIdealRing (TrivSqZeroExt (R_56.S prm) prm.D)ᵐᵒᵖ := P_66_right_R_56 prm
  exact weakGlobalDim_trivSqZeroExt_eq_two (R_56.smul_eq_zero_imp prm)
    (R_56.exists_op_smul_eq_zero prm) one_ne_zero (R_56.t_ne_zero prm) (R_56.op_t_smul_one prm)

end DartLean
