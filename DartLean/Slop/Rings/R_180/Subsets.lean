module

public import DartLean.Slop.Rings.R_180.Def
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

open Quaternion

namespace DartLean

@[dart_ring_fact]
theorem R_180_jacobson_eq : Ring.jacobson R_180 = ⊥ := by
  dsimp [R_180]
  have := Ideal.bot_isMaximal (K := Quaternion ℚ)
  exact le_antisymm (Ring.jacobson_le_of_isMaximal ⊥) bot_le

@[dart_ring_fact]
theorem R_180_units_eq : units R_180 = {x : R_180 | x ≠ 0} := by
  dsimp [units, R_180]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_180_zeroDivisors_eq : zeroDivisors R_180 = {0} := by
  dsimp [R_180, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_180_idempotents_eq : idempotents R_180 = {0, 1} := by
  dsimp [R_180, idempotents]
  ext x
  simp [IsIdempotentElem.iff_eq_zero_or_one]

@[dart_ring_fact]
theorem R_180_nilpotents_eq : nilpotents R_180 = {0} := by
  dsimp [R_180, nilpotents]
  ext x
  simp [isNilpotent_iff_eq_zero]

instance R_180_isLocalRing : IsLocalRing R_180 := isLocalRing_of_divisionRing R_180

/-- **`SUBSET_000010` for `RING_000180`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_180_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_180 = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing R_180

end DartLean
