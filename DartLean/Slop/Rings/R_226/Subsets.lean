module

public import DartLean.Slop.Rings.R_226.Def

@[expose] public section

/-! # The maximal ideal and Jacobson radical of real-analytic germs -/

namespace DartLean

@[dart_ring_fact]
theorem R_226_maximalIdeal_eq : IsLocalRing.maximalIdeal R_226 = Ideal.span {R_226.X} :=
  R_226.maximalIdeal_eq_span_X

@[dart_ring_fact]
theorem R_226_jacobson_eq : Ring.jacobson R_226 = Ideal.span {R_226.X} :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_226).trans R_226.maximalIdeal_eq_span_X

end DartLean
