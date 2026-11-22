module

public import DartLean.Slop.Rings.R_64.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_64.P_23

@[expose] public section

open Cardinal PowerSeries

namespace DartLean

@[dart_ring_fact]
theorem R_64_zeroDivisors_eq : zeroDivisors R_64 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_64_idempotents_eq : idempotents R_64 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_64_nilpotents_eq : nilpotents R_64 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_64_units_eq : units R_64 = {x | PowerSeries.constantCoeff x.val ≠ 0} := by
  ext x
  constructor
  · intro hx
    have : IsUnit x.val := hx.map (R_64.val : R_64 →+* PowerSeries ℚ)
    exact (isUnit_iff_ne_zero.mp ((PowerSeries.isUnit_iff_constantCoeff.mp this)))
  · intro h
    have h0 : PowerSeries.constantCoeff x.val ≠ 0 := h
    have hinv : (x.val)⁻¹ ∈ R_64 := by
      have h1 := congrArg (PowerSeries.coeff 1) (PowerSeries.mul_inv_cancel x.val h0)
      have hx1 : PowerSeries.coeff 1 x.val = 0 := x.property
      rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
      simp [hx1] at h1
      exact mem_R_64.mpr (h1.resolve_left h0)
    exact IsUnit.of_mul_eq_one ⟨x.val⁻¹, hinv⟩ (Subtype.ext (PowerSeries.mul_inv_cancel x.val h0))

local instance : IsLocalRing R_64 := P_23_R_64

/-- **The maximal ideal of `ℚ[[x², x³]]`**: the elements with zero constant term, `(x², x³)`. -/
@[dart_ring_fact]
theorem R_64_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_64 : Set R_64) = {x | PowerSeries.constantCoeff x.val = 0} := by
  have h := R_64_units_eq
  rw [units_eq_compl_maximalIdeal] at h
  ext x
  have hx := Set.ext_iff.mp h x
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hx ⊢
  tauto

/-- **The Jacobson radical of `ℚ[[x², x³]]`** is its maximal ideal. -/
@[dart_ring_fact]
theorem R_64_jacobson_eq :
    (Ring.jacobson R_64 : Set R_64) = {x | PowerSeries.constantCoeff x.val = 0} := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_64_maximalIdeal_eq

end DartLean
