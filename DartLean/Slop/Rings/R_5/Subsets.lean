module

public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

open Cardinal

namespace DartLean

@[dart_ring_fact]
theorem R_5_units_eq : units R_5 = {x : R_5 | x ≠ 0} := by
  dsimp [units, R_5]
  ext x
  exact isUnit_iff_ne_zero

instance R_5_isLocalRing : IsLocalRing R_5 := isLocalRing_of_divisionRing R_5

/-- **`SUBSET_000010` for `RING_000005`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_5_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_5 = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing R_5

end DartLean
