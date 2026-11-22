module

public import DartLean.Rings.R_2.Def
public import DartLean.Ring
public import Mathlib.RingTheory.KrullDimension.Basic

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_2_jacobson_eq : Ring.jacobson R_2 = ⊥ :=
  le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_2_units_eq : units R_2 = Set.univ \ {0} := by
  dsimp [units, R_2]
  ext x
  simp

@[dart_ring_fact]
theorem R_2_zeroDivisors_eq : zeroDivisors R_2 = {0} := by
  dsimp [R_2, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_2_idempotents_eq : idempotents R_2 = {0, 1} := by
  dsimp [R_2, idempotents]
  ext x
  simp

@[dart_ring_fact]
theorem R_2_nilpotents_eq : nilpotents R_2 = {0} := by
  dsimp [R_2, nilpotents]
  simp

end DartLean
