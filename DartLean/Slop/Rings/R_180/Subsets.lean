module

public import DartLean.Slop.Rings.R_180.Def
public import DartLean.Ring
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

open Quaternion

namespace DartLean


instance R_180_isLocalRing : IsLocalRing R_180 := isLocalRing_of_divisionRing R_180

/-- **`SUBSET_000010` for `RING_000180`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_180_maximalIdeal_eq : IsLocalRing.nonunitsIdeal R_180 = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing R_180

end DartLean
