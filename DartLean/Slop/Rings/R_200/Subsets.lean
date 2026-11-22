module

public import DartLean.Slop.Rings.R_200.Def
public import DartLean.Slop.Rings.R_200.P_2
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

namespace DartLean

instance R_200_isLocalRing (prm : R_200.Param) : IsLocalRing (R_200 prm) :=
  isLocalRing_of_divisionRing (R_200 prm)

/-- **`SUBSET_000010` for `RING_000200`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_200_maximalIdeal_eq (prm : R_200.Param) : IsLocalRing.nonunitsIdeal (R_200 prm) = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing (R_200 prm)

end DartLean
