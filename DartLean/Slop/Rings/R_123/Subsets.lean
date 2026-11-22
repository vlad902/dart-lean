module

public import DartLean.Slop.Rings.R_123.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

open PowerSeries

namespace DartLean

@[dart_ring_fact]
theorem R_123_zeroDivisors_eq : zeroDivisors R_123 = {0} := by
  dsimp [zeroDivisors]; ext x; simp

@[dart_ring_fact]
theorem R_123_idempotents_eq : idempotents R_123 = {0, 1} := by
  dsimp [idempotents]; ext x; simp

@[dart_ring_fact]
theorem R_123_nilpotents_eq : nilpotents R_123 = {0} := by
  dsimp [nilpotents]; ext x; simp

@[dart_ring_fact]
theorem R_123_units_eq : units R_123 = (IsLocalRing.maximalIdeal R_123 : Set R_123)ᶜ :=
  units_eq_compl_maximalIdeal R_123

/-- **The maximal ideal of `ℚ̄ + Xℂ⟦X⟧`**: the elements with vanishing constant term. -/
@[dart_ring_fact]
theorem R_123_maximalIdeal_eq :
    (IsLocalRing.maximalIdeal R_123 : Set R_123) = {f : R_123 | constantCoeff (f : PowerSeries ℂ) = 0} := by
  ext f
  rw [SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, R_123_isUnit_iff, not_not]
  rfl

/-- **The Jacobson radical of `ℚ̄ + Xℂ⟦X⟧`** is its maximal ideal. -/
@[dart_ring_fact]
theorem R_123_jacobson_eq :
    (Ring.jacobson R_123 : Set R_123) = {f : R_123 | constantCoeff (f : PowerSeries ℂ) = 0} := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
  exact R_123_maximalIdeal_eq

end DartLean
