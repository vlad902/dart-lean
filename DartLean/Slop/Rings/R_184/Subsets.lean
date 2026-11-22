module

public import DartLean.Slop.Rings.R_184.Def
public import DartLean.Ring
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DartLean

@[dart_ring_fact]
theorem R_184_units_eq : units R_184 = {f | PowerSeries.constantCoeff f ≠ 0} := by
  ext f
  change IsUnit (f : PowerSeries ℚ) ↔ ¬ PowerSeries.constantCoeff f = 0
  exact PowerSeries.isUnit_iff_constantCoeff.trans isUnit_iff_ne_zero

/-- `J(ℚ⟦X⟧) = (X)`. -/
@[dart_ring_fact]
theorem R_184_jacobson_eq :
    Ring.jacobson R_184 = Ideal.span {(PowerSeries.X : PowerSeries ℚ)} := by
  have h : Ring.jacobson (PowerSeries ℚ) = Ideal.span {(PowerSeries.X : PowerSeries ℚ)} := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  exact h

local instance : IsLocalRing R_184 := inferInstanceAs (IsLocalRing (PowerSeries ℚ))

/-- The maximal ideal of `ℚ⟦X⟧` is `(X)`. -/
@[dart_ring_fact]
theorem R_184_maximalIdeal_eq :
    IsLocalRing.maximalIdeal R_184 = Ideal.span {(PowerSeries.X : PowerSeries ℚ)} :=
  PowerSeries.maximalIdeal_eq_span_X (k := ℚ)

end DartLean
