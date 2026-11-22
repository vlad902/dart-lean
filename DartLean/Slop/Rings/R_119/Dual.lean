module

public import DartLean.Slop.Rings.R_119.Def
public import Mathlib.Algebra.DualNumber
public import Mathlib.Tactic.NoncommRing

@[expose] public section

namespace DartLean

/-! # A dual-number quotient of `RING_000119`

DART justifies several of `RING_000119`'s recorded values by "it admits `k[x,x⁻¹]` as a quotient"
(`PROP_000003`, `PROP_000014`, `PROP_000044`).  Any *further* quotient of `ℚ[t,t⁻¹]` serves the
same purpose and is much cheaper to build in Lean, so we use the smallest interesting one:
`ℚ[t,t⁻¹] ↠ ℚ[t,t⁻¹]/(t-1)² = ℚ[ε]`, the **dual numbers**, i.e.

  `φ : R_119 → ℚ[ε]`,  `x ↦ 1 + ε`,  `y ↦ 1 - ε`

(well defined because `(1 + ε)(1 - ε) = 1 - ε² = 1`).  Its kernel is a proper nonzero two-sided
ideal (`PROP_000003`), `ℚ[ε]` is not von Neumann regular because `ε` is a nonzero square-zero
element (`PROP_000014`), and `ℚ[ε]` is a nontrivial commutative ring, hence has IBN
(`PROP_000044`). -/

open DualNumber

/-- `ℚ⟨x, y⟩ → ℚ[ε]`, `x ↦ 1 + ε`, `y ↦ 1 - ε`. -/
noncomputable def R_119ToDualFree : R_119Free →ₐ[ℚ] DualNumber ℚ :=
  FreeAlgebra.lift ℚ ![1 + ε, 1 - ε]

@[simp] theorem R_119ToDualFree_X0 : R_119ToDualFree R_119.X0 = 1 + ε := by
  simp [R_119ToDualFree, R_119.X0, FreeAlgebra.lift_ι_apply]

@[simp] theorem R_119ToDualFree_Y0 : R_119ToDualFree R_119.Y0 = 1 - ε := by
  simp [R_119ToDualFree, R_119.Y0, FreeAlgebra.lift_ι_apply]

theorem one_add_eps_mul_one_sub_eps : (1 + ε) * (1 - ε) = (1 : DualNumber ℚ) := by
  noncomm_ring
  simp [DualNumber.eps_mul_eps]

namespace R_119

/-- The dual-number quotient `R_119 → ℚ[ε]`, `x ↦ 1 + ε`, `y ↦ 1 - ε`. -/
noncomputable def toDual : R_119 →ₐ[ℚ] DualNumber ℚ :=
  RingQuot.liftAlgHom ℚ ⟨R_119ToDualFree, by
    rintro _ _ ⟨⟩
    rw [map_mul, map_one, R_119ToDualFree_X0, R_119ToDualFree_Y0, one_add_eps_mul_one_sub_eps]⟩

@[simp] theorem toDual_mk (t : R_119Free) : toDual (mk t) = R_119ToDualFree t := by
  rw [toDual, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

@[simp] theorem toDual_x : toDual x = 1 + ε := by rw [x, toDual_mk, R_119ToDualFree_X0]

@[simp] theorem toDual_y : toDual y = 1 - ε := by rw [y, toDual_mk, R_119ToDualFree_Y0]

theorem toDual_y_mul_x : toDual (y * x) = 1 := by
  rw [map_mul, toDual_x, toDual_y]
  noncomm_ring
  simp [DualNumber.eps_mul_eps]

end R_119

/-- `ε` annihilates everything from both sides: `ε · d · ε = 0`. -/
theorem eps_mul_mul_eps (d : DualNumber ℚ) : ε * d * ε = 0 := by
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq d, mul_add, add_mul, DualNumber.eps,
    TrivSqZeroExt.inr_mul_inl, TrivSqZeroExt.inr_mul_inr, TrivSqZeroExt.inr_mul_inr,
    zero_mul, add_zero]

end DartLean
