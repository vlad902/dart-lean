module

public import DartLean.Slop.Rings.R_27.Def
public import DartLean.Ring
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_27_units_eq :
    units R_27 = { f : R_27 | PowerSeries.constantCoeff f ≠ 0 } := by
  dsimp [units, R_27]
  ext f
  change IsUnit f ↔ PowerSeries.constantCoeff f ≠ 0
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]

@[dart_ring_fact]
theorem R_27_zeroDivisors_eq : zeroDivisors R_27 = {0} := by
  dsimp [R_27, zeroDivisors]
  ext x
  exact (not_congr (mem_nonZeroDivisors_iff_ne_zero (M₀ := PowerSeries ℝ))).trans not_not

@[dart_ring_fact]
theorem R_27_idempotents_eq : idempotents R_27 = {0, 1} := by
  dsimp [R_27, idempotents]
  ext x
  exact IsIdempotentElem.iff_eq_zero_or_one (G₀ := PowerSeries ℝ)

@[dart_ring_fact]
theorem R_27_nilpotents_eq : nilpotents R_27 = {0} := by
  dsimp [R_27, nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- `J(ℝ⟦X⟧) = (X)`. -/
@[dart_ring_fact]
theorem R_27_jacobson_eq :
    Ring.jacobson R_27 = Ideal.span {(PowerSeries.X : PowerSeries ℝ)} := by
  have h : Ring.jacobson (PowerSeries ℝ) = Ideal.span {(PowerSeries.X : PowerSeries ℝ)} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  exact h

local instance : IsLocalRing R_27 := inferInstanceAs (IsLocalRing (PowerSeries ℝ))

/-- The maximal ideal of `ℝ⟦X⟧` is `(X)`. -/
@[dart_ring_fact]
theorem R_27_maximalIdeal_eq :
    IsLocalRing.maximalIdeal R_27 = Ideal.span {(PowerSeries.X : PowerSeries ℝ)} :=
  PowerSeries.maximalIdeal_eq_span_X (k := ℝ)

end DartLean
