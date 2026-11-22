module

public import DartLean.Slop.Rings.R_34.Def
public import DartLean.Slop.Rings.R_34.P_113

@[expose] public section

open Cardinal Polynomial

namespace DartLean

@[dart_ring_fact]
theorem R_34_jacobson_eq : Ring.jacobson R_34 = ⊥ := by
  rw [← Ideal.jacobson_bot, ← Ideal.radical_eq_jacobson]
  exact nilradical_eq_zero R_34

@[dart_ring_fact]
theorem R_34_zeroDivisors_eq : zeroDivisors R_34 = {0} := by
  dsimp [zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_34_idempotents_eq : idempotents R_34 = {0, 1} := by
  dsimp [idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_34_nilpotents_eq : nilpotents R_34 = {0} := by
  dsimp [nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

/-- The units of `ℤ[(1+√-19)/2]` are `±1`. -/
@[dart_ring_fact]
theorem R_34_units_eq : units R_34 = {1, -1} := by
  ext x
  exact R_34_isUnit_iff

end DartLean
