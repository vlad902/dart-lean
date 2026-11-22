module

public import DartLean.Slop.Rings.R_84.Def
public import DartLean.Ring

@[expose] public section

open Cardinal Filter Topology

namespace DartLean

@[dart_ring_fact]
theorem R_84_zeroDivisors_eq : zeroDivisors R_84 = {0} := by
  dsimp [R_84, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_84_idempotents_eq : idempotents R_84 = {0, 1} := by
  dsimp [R_84, idempotents]
  ext x
  simp only [IsIdempotentElem, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro h
    have h2 : x * (x - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp h2 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

@[dart_ring_fact]
theorem R_84_nilpotents_eq : nilpotents R_84 = {0} := by
  dsimp [R_84, nilpotents]
  simp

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
