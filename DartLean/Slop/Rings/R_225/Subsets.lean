module

public import DartLean.Slop.Rings.R_225.Def

@[expose] public section

/-! # The maximal ideal and Jacobson radical of continuous germs -/

namespace DartLean

@[dart_ring_fact]
theorem R_225_maximalIdeal_eq : IsLocalRing.maximalIdeal R_225 = RingHom.ker R_225.eval :=
  Ideal.ext R_225.mem_maximalIdeal_iff

@[dart_ring_fact]
theorem R_225_jacobson_eq : Ring.jacobson R_225 = RingHom.ker R_225.eval :=
  (IsLocalRing.ringJacobson_eq_maximalIdeal R_225).trans R_225_maximalIdeal_eq

end DartLean
