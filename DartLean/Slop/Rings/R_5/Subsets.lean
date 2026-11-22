module

public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_5_jacobson_eq : Ring.jacobson R_5 = ⊥ :=
  IsSimpleModule.jacobson_eq_bot R_5 R_5

@[dart_ring_fact]
theorem R_5_units_eq : units R_5 = {x : R_5 | x ≠ 0} := by
  dsimp [units, R_5]
  ext x
  exact isUnit_iff_ne_zero

@[dart_ring_fact]
theorem R_5_zeroDivisors_eq : zeroDivisors R_5 = {0} := by
  dsimp [R_5, zeroDivisors]
  simp

@[dart_ring_fact]
theorem R_5_idempotents_eq : idempotents R_5 = {0, 1} := by
  dsimp [R_5, idempotents]
  ext x
  simp

@[dart_ring_fact]
theorem R_5_nilpotents_eq : nilpotents R_5 = {0} := by
  dsimp [R_5, nilpotents]
  ext x
  simp

instance R_5_isLocalRing : IsLocalRing R_5 := isLocalRing_of_divisionRing R_5

/-- **`SUBSET_000010` for `RING_000005`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_5_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_5 = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing R_5

end DartLean
