module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Rings.R_64.Def

@[expose] public section

open PowerSeries

namespace DartLean

/-- The second and third coefficients of a product of power series, expanded. -/
theorem R_64_coeff_two_mul (f g : PowerSeries ℚ) :
    coeff 2 (f * g) = coeff 0 f * coeff 2 g + coeff 1 f * coeff 1 g + coeff 2 f * coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

theorem R_64_coeff_three_mul (f g : PowerSeries ℚ) :
    coeff 3 (f * g) = coeff 0 f * coeff 3 g + coeff 1 f * coeff 2 g + coeff 2 f * coeff 1 g
      + coeff 3 f * coeff 0 g := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [Finset.sum_range_succ]

/-- `x²`, as an element of `ℚ[[x², x³]]`. -/
noncomputable def a_64 : R_64 := ⟨X ^ 2, X_pow_mem_R_64 (by omega)⟩

/-- `x³`, as an element of `ℚ[[x², x³]]`. -/
noncomputable def b_64 : R_64 := ⟨X ^ 3, X_pow_mem_R_64 (by omega)⟩

/-- DART records `RING_000064 × PROP_000067` as **lacks, on the left**, with the reason
"`(x², x³)` is not principal".  Formalized exactly that way, by three coefficient comparisons:
a generator `g` of `(x², x³)` has `g₀ = g₁ = 0`; from `x² = g·h` one gets `g₂h₀ = 1`, so `g₂ ≠ 0`;
from `x³ = g·k` the degree-`2` coefficient forces `k₀ = 0`, and then the degree-`3` coefficient of
`g·k` is `g₂k₁ + g₃k₀ = 0 ≠ 1`, because `k₁ = 0` is exactly membership of `k` in `ℚ[[x², x³]]`. -/
@[dart_ring_property]
theorem not_P_67_left_R_64 : ¬ P_67.left R_64 := by
  dsimp [P_67, RingProperty.left]
  intro hbez
  obtain ⟨g, hg⟩ := (IsBezout.iff_span_pair_isPrincipal.mp hbez a_64 b_64).principal
  have hg' : Ideal.span ({a_64, b_64} : Set R_64) = Ideal.span {g} := hg
  -- `g₀ = 0`
  have hgmem : g ∈ Ideal.span ({a_64, b_64} : Set R_64) := by
    rw [hg']; exact Ideal.mem_span_singleton_self g
  obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.mp hgmem
  have hG0 : coeff 0 (g : PowerSeries ℚ) = 0 := by
    have := congrArg (Subtype.val (p := fun f => f ∈ R_64)) hcd
    rw [← this]
    simp [a_64, b_64]
  have hG1 : coeff 1 (g : PowerSeries ℚ) = 0 := g.property
  -- `x² = g · h`
  have hag : g ∣ a_64 := by
    rw [← Ideal.mem_span_singleton, ← hg']
    exact Ideal.subset_span (by simp)
  have hbg : g ∣ b_64 := by
    rw [← Ideal.mem_span_singleton, ← hg']
    exact Ideal.subset_span (by simp)
  obtain ⟨h, hh⟩ := hag
  obtain ⟨k, hk⟩ := hbg
  have hh' : (X : PowerSeries ℚ) ^ 2 = (g : PowerSeries ℚ) * (h : PowerSeries ℚ) :=
    congrArg (Subtype.val (p := fun f => f ∈ R_64)) hh
  have hk' : (X : PowerSeries ℚ) ^ 3 = (g : PowerSeries ℚ) * (k : PowerSeries ℚ) :=
    congrArg (Subtype.val (p := fun f => f ∈ R_64)) hk
  have hK1 : coeff 1 (k : PowerSeries ℚ) = 0 := k.property
  -- `g₂ h₀ = 1`
  have h2 : coeff 2 (g : PowerSeries ℚ) * coeff 0 (h : PowerSeries ℚ) = 1 := by
    have := congrArg (fun f => coeff 2 f) hh'
    simp only [R_64_coeff_two_mul, hG0, hG1, zero_mul] at this
    simpa [PowerSeries.coeff_X_pow] using this.symm
  have hG2 : coeff 2 (g : PowerSeries ℚ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h2
    exact zero_ne_one h2
  -- `k₀ = 0`
  have hK0 : coeff 0 (k : PowerSeries ℚ) = 0 := by
    have := congrArg (fun f => coeff 2 f) hk'
    simp only [R_64_coeff_two_mul, hG0, hG1, zero_mul] at this
    have h0 : coeff 2 (g : PowerSeries ℚ) * coeff 0 (k : PowerSeries ℚ) = 0 := by
      simpa [PowerSeries.coeff_X_pow] using this.symm
    exact (mul_eq_zero.mp h0).resolve_left hG2
  -- degree `3` is now impossible
  have h3 := congrArg (fun f => coeff 3 f) hk'
  simp only [R_64_coeff_three_mul, hG0, hG1, hK0, hK1, zero_mul, mul_zero] at h3
  simp [PowerSeries.coeff_X_pow] at h3

end DartLean
