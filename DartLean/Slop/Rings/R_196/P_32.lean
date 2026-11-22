module

public import DartLean.Slop.Rings.R_196.Specialize
public import DartLean.RingProperties.P_32.Def

@[expose] public section

namespace DartLean

universe u

open R_196 TrivSqZeroExt FreeField R196

/-- `PROP_000032` fails for `RING_000196`: with `a = (x11, 0)`, `b = (0, [x11⁻¹])`,
`x = (x'11, 0)` we have `ab = 0` but `axb = (0, [x11 x'11 x11⁻¹]) ≠ 0`. Otherwise
`w · x11 = x11 x'11` in `W`, which `ψ1 : W → M₂(ℚ)` turns into `ψ1(w) e11 = e11 [[0,1],[1,0]]`,
false in the `(1,2)` entry. -/
@[dart_ring_property]
theorem not_P_32_R_196 (prm : R_196.Param.{u}) : ¬ P_32 (R_196 prm) := by
  intro h
  have h' : ∀ a b : T prm, a * b = 0 → ∀ x, a * x * b = 0 := h
  have hφ : φ prm (gen 0) ≠ 0 := (map_ne_zero_iff _ φ_injective).mpr (gen_ne_zero 0)
  have hab : (inl (gen 0) : T prm) * inr (mk (φ prm (gen 0))⁻¹) = 0 := by
    rw [inl_mul_inr, smul_mk, mul_inv_cancel₀ hφ, mk_eq_zero.mpr ⟨1, map_one _⟩, inr_zero]
  have hx := h' _ _ hab (inl (gen 4))
  rw [inl_mul_inl, inl_mul_inr, smul_mk] at hx
  have h0 : mk (φ prm (gen 0 * gen 4) * (φ prm (gen 0))⁻¹) = 0 := by
    simpa using congrArg snd hx
  obtain ⟨w, hw⟩ := mk_eq_zero.mp h0
  have hW : w * toW (gen 0) = toW (gen 0 * gen 4) := prm.injective (by
    rw [map_mul, hw, ← φ_apply, ← φ_apply, inv_mul_cancel_right₀ hφ])
  have h1 := congrArg ψ1 hW
  rw [map_mul, map_mul, map_mul, ψ1_toW_gen, ψ1_toW_gen] at h1
  have h2 := congrFun (congrFun h1 0) 1
  simp [g1, Matrix.mul_apply, Fin.sum_univ_two] at h2

end DartLean
