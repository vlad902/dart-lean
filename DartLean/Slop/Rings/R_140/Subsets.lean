module

public import DartLean.Slop.Rings.R_140.Def
public import DartLean.Slop.Rings.R_140.P_2
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

namespace DartLean

instance R_140_isLocalRing : IsLocalRing R_140 := isLocalRing_of_isDivisionRing P_2_R_140

/-- **`SUBSET_000010` for `RING_000140`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_140_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_140 = ⊥ :=
  nonunitsIdeal_eq_bot_of_isDivisionRing P_2_R_140

end DartLean
