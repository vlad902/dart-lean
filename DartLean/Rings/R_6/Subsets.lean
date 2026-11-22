module

public import DartLean.Rings.R_6.Def
public import DartLean.Rings.R_1.Subsets
public import Mathlib.RingTheory.Jacobson.Polynomial

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_6_jacobson_eq : Ring.jacobson R_6 = ⊥ := by
  dsimp [R_6]
  apply Ring.jacobson_polynomial_eq_bot_of_jacobson_eq_bot
  exact R_1_jacobson_eq

@[dart_ring_fact]
theorem R_6_units_eq : units R_6 = {1, -1} := by
  dsimp [R_6, units]
  ext u
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨r, hr, hru⟩ := Polynomial.isUnit_iff.mp h
    have := Int.isUnit_iff.mp hr
    simp [← hru]
    norm_cast
  · rcases h with rfl | rfl <;> simp

@[dart_ring_fact]
theorem R_6_zeroDivisors_eq : zeroDivisors R_6 = {0} := by
  dsimp [R_6, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_6_idempotents_eq : idempotents R_6 = {0, 1} := by
  dsimp [R_6, idempotents]
  ext x
  simp

@[dart_ring_fact]
theorem R_6_nilpotents_eq : nilpotents R_6 = {0} := by
  dsimp [R_6, nilpotents]
  simp

end DartLean
