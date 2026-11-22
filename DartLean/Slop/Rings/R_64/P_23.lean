module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_64.Def

@[expose] public section

open PowerSeries

namespace DartLean

/-- The inverse in `ℚ⟦x⟧` of an element of `ℚ[[x², x³]]` with nonzero constant term again has no
linear term: `0 = coeff 1 (f * f⁻¹) = f₀ · (f⁻¹)₁`. -/
theorem inv_mem_R_64 {f : PowerSeries ℚ} (hf : f ∈ R_64)
    (h0 : PowerSeries.constantCoeff f ≠ 0) : f⁻¹ ∈ R_64 := by
  have hmul : f * f⁻¹ = 1 := PowerSeries.mul_inv_cancel f h0
  have h1 : PowerSeries.coeff 1 (f * f⁻¹) = 0 := by rw [hmul]; simp
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
  rw [mem_R_64] at hf ⊢
  simp [hf, PowerSeries.coeff_zero_eq_constantCoeff] at h1
  tauto

theorem isUnit_of_constantCoeff_ne_zero {z : R_64}
    (hz : PowerSeries.constantCoeff (z : PowerSeries ℚ) ≠ 0) : IsUnit z := by
  refine IsUnit.of_mul_eq_one (⟨(z : PowerSeries ℚ)⁻¹, inv_mem_R_64 z.property hz⟩ : R_64) ?_
  exact Subtype.ext (PowerSeries.mul_inv_cancel _ hz)

/-- `ℚ[[x², x³]]` is local, with maximal ideal `(x², x³)`. -/
@[dart_ring_property]
theorem P_23_R_64 : P_23 R_64 := by
  dsimp [P_23]
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦ ?_
  by_cases h : PowerSeries.constantCoeff (a : PowerSeries ℚ) = 0
  · refine Or.inr (isUnit_of_constantCoeff_ne_zero ?_)
    have hval : ((1 - a : R_64) : PowerSeries ℚ) = 1 - (a : PowerSeries ℚ) := rfl
    rw [hval, map_sub, map_one, h, sub_zero]
    exact one_ne_zero
  · exact Or.inl (isUnit_of_constantCoeff_ne_zero h)

end DartLean
