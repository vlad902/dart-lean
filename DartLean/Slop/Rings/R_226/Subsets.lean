module

public import DartLean.Slop.Rings.R_226.Def
public import DartLean.Slop.Annihilators.UnitsZeroDivisorsLemmas

@[expose] public section

/-! # The maximal ideal, Jacobson radical and units of real-analytic germs -/

namespace DartLean

@[dart_ring_fact]
theorem R_226_maximalIdeal_eq : IsLocalRing.maximalIdeal R_226 = Ideal.span {R_226.X} :=
  R_226.maximalIdeal_eq_span_X

@[dart_ring_fact]
theorem R_226_jacobson_eq : Ring.jacobson R_226 = Ideal.span {R_226.X} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_226).trans R_226.maximalIdeal_eq_span_X

/-- The units are the germs that do not vanish at zero. -/
@[dart_ring_fact]
theorem R_226_units_eq : units R_226 = {a : R_226 | R_226.eval a ≠ 0} := by
  rw [units_eq_compl_maximalIdeal]
  ext a
  exact (R_226.mem_maximalIdeal_iff a).not

end DartLean
