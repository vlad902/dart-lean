module

public import DartLean.Slop.RingProperties.P_150.Def
public import DartLean.Slop.Rings.R_132.CurvePoints
public import DartLean.Slop.Rings.R_132.P_114

@[expose] public section

open MvPolynomial

namespace DartLean

universe u

/-! # `RING_000132` is not Henselian (`PROP_000150`)

`T² + T + y` is monic over `R_132`, with the simple residual root `0` (`y ∈ 𝔪`, derivative `1`).
A root would map, under the curve map `x ↦ 0, y ↦ w⁷, z ↦ w³` into `𝔽(w)` (a point of
`x² + y³ + z⁷` in characteristic `2`), to a root of `T² + T + w⁷`, which does not exist
(`R_132.no_root`).  (DaRT's write-up argues in `Frac R_132` instead.) -/

namespace R_132

variable (prm : R_132.Param.{u})

/-- The curve `(0, w⁷, w³)`. -/
noncomputable def vY : Fin 3 → Polynomial prm.F := ![0, Polynomial.X ^ 7, Polynomial.X ^ 3]

theorem vY_f : aeval (vY prm) (f_132 prm) = 0 := by
  have h2 : (2 : Polynomial prm.F) = 0 := R_132.P114.two_eq_zero_of_hom prm Polynomial.C
  simp only [f_132, vY, map_add, map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [← pow_mul, ← pow_mul, zero_pow two_ne_zero, zero_add, ← two_mul, h2, zero_mul]

theorem vY_zero (i : Fin 3) : (vY prm i).eval 0 = 0 := by
  fin_cases i <;> simp [vY]

end R_132

open R_132 in
/-- **`RING_000132` is not Henselian.** -/
@[dart_ring_property]
theorem not_P_150_R_132 (prm : R_132.Param.{u}) : ¬ P_150 (R_132 prm) := by
  rintro ⟨_, h⟩
  have hH : HenselianLocalRing (Localization.AtPrime (m_132 prm)) := h
  set y := var prm 1
  set f : Polynomial (Localization.AtPrime (m_132 prm)) :=
    Polynomial.X ^ 2 + (Polynomial.X + Polynomial.C y) with hf
  have hmon : f.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    rw [Polynomial.degree_X_add_C]
    exact_mod_cast (show (1 : ℕ) < 2 by norm_num)
  have h₁ : f.eval 0 ∈ IsLocalRing.maximalIdeal _ := by
    simpa [hf] using var_mem_maximalIdeal prm 1
  have h₂ : IsUnit (f.derivative.eval 0) := by
    simp [hf]
  obtain ⟨a, ha, -⟩ := hH.is_henselian f hmon 0 h₁ h₂
  have hroot : a ^ 2 + a + y = 0 := by
    have := ha.eq_zero
    simpa [hf, add_assoc] using this
  have := congrArg (curveHom prm (vY prm) (vY_f prm) (vY_zero prm)) hroot
  rw [map_add, map_add, map_pow, curveHom_var, map_zero] at this
  exact no_root prm _ this

end DartLean
