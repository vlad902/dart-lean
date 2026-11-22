module

public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Ring

@[expose] public section

open Cardinal Filter Topology

namespace DartLean

@[dart_ring_fact]
theorem R_84_units_eq : units R_84 = {x : PadicInt 2 | ‖x‖ = 1} := by
  ext x
  exact PadicInt.isUnit_iff

/-- `J(ℤ_[2]) = (2)`. -/
@[dart_ring_fact]
theorem R_84_jacobson_eq : Ring.jacobson R_84 = Ideal.span {(2 : PadicInt 2)} := by
  have h : Ring.jacobson (PadicInt 2) = Ideal.span {(2 : PadicInt 2)} := by
    have := PadicInt.maximalIdeal_eq_span_p (p := 2)
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, this]
    simp
  exact h

local instance : IsLocalRing R_84 := inferInstanceAs (IsLocalRing (PadicInt 2))

/-- The maximal ideal of `ℤ_[2]` is `(2)`. -/
@[dart_ring_fact]
theorem R_84_maximalIdeal_eq : IsLocalRing.maximalIdeal R_84 = Ideal.span {(2 : PadicInt 2)} := by
  have := PadicInt.maximalIdeal_eq_span_p (p := 2)
  exact this

end DartLean
