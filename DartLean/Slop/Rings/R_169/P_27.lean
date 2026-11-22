module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_169.Def

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_169

/-- The substitution `D → ℚ[z]`: `x₀ ↦ z`, `u ↦ 1`, everything else `↦ 0`. -/
noncomputable def hD : VarD169 → Polynomial ℚ
  | .x 0 => Polynomial.X
  | .u => 1
  | _ => 0

/-- The composite `T → D → ℚ[z]`, `b₀ ↦ z`. -/
noncomputable def gT : T169sub →+* Polynomial ℚ :=
  ((MvPolynomial.aeval hD : D_169 →ₐ[ℚ] Polynomial ℚ) : D_169 →+* Polynomial ℚ).comp
    (f_169 : T169sub →+* D_169)

/-- The induced surjection `R_169 ↠ ℚ[z]`; it kills `I` because `I ≤ ker f`. -/
noncomputable def φ : R_169 →+* Polynomial ℚ :=
  Ideal.Quotient.lift I_169 gT fun p hp => by
    have : (f_169 : T169sub →+* D_169) p = 0 := I_169_le_Pker_169 hp
    have h2 : f_169 p = 0 := this
    simp only [gT, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe, h2, map_zero]

theorem φ_π_b0 : φ (π_169 (X (.b 0))) = Polynomial.X := by
  change gT (X (.b 0)) = Polynomial.X
  simp [gT, hD]

end R_169

/-- `RING_000169` lacks stable range 1 (`PROP_000027`): it surjects onto `ℚ[z]` (`b₀ ↦ z`, everything
else `↦ 0` or `1`), and the unimodular pair `(z, 1 - z²)` has no stable-range witness there. -/
@[dart_ring_property]
theorem not_P_27_R_169 : ¬ P_27 R_169 := by
  refine StableRangeRefute.not_isStableRange1_of_hom R_169.φ (π_169 (X (.b 0)))
    (1 - π_169 (X (.b 0)) ^ 2) (π_169 (X (.b 0))) (by ring) fun s => ?_
  rw [map_sub, map_one, map_pow, R_169.φ_π_b0]
  exact StableRangeRefute.not_isUnit_X_add_mul_one_sub_X_sq s

end DartLean
