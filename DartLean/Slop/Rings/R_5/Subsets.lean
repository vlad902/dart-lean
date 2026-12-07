module

public import DartLean.Slop.Rings.R_5.Def
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

open Cardinal

namespace DartLean

/-- **`SUBSET_000010` for `RING_000005`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_5_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_5 = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing R_5

end DartLean
