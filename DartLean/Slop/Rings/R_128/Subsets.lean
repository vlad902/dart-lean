module

public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas
public import DartLean.Slop.Rings.R_128.Dimension

@[expose] public section

namespace DartLean

/-- The maximal ideal of `R_128` (`R_128.maximalIdeal_eq_span`). -/
@[dart_ring_fact]
theorem R_128_maximalIdeal_eq (prm : R_128.Param) :
    IsLocalRing.maximalIdeal (R_128 prm) = Ideal.span {2, R_128.xZero prm} :=
  R_128.maximalIdeal_eq_span prm

/-- **Units** of `R_128`: the complement of `(2, x₀)`. -/
@[dart_ring_fact]
theorem R_128_units_eq (prm : R_128.Param) :
    units (R_128 prm) = (Ideal.span {2, R_128.xZero prm} : Set (R_128 prm))ᶜ := by
  rw [units_eq_compl_maximalIdeal, R_128_maximalIdeal_eq]

/-- **The Jacobson radical** of Akizuki's local domain is its maximal ideal `(2, x₀)`. -/
@[dart_ring_fact]
theorem R_128_jacobson_eq (prm : R_128.Param) :
    Ring.jacobson (R_128 prm) = Ideal.span {2, R_128.xZero prm} := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, R_128.maximalIdeal_eq_span]

end DartLean
