module

public import DartLean.Slop.Rings.R_156.Def
public import DartLean.Slop.Rings.R_156.Properties
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

namespace DartLean

instance R_156_isLocalRing : IsLocalRing R_156 := isLocalRing_of_isDivisionRing P_2_R_156

/-- **`SUBSET_000010` for `RING_000156`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_156_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_156 = ⊥ :=
  nonunitsIdeal_eq_bot_of_isDivisionRing P_2_R_156

end DartLean
