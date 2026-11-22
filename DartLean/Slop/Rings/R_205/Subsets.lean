module

public import DartLean.Slop.Rings.R_205.Def
public import DartLean.Slop.RingTheorems.T_100031

@[expose] public section

namespace DartLean

instance R_205_isLocalRing (prm : R_205.Param) : IsLocalRing (R_205 prm) :=
  isLocalRing_of_divisionRing (R_205 prm)

/-- **`SUBSET_000010` for `RING_000205`**: a division ring's unique maximal left ideal (its
nonunits) is `0` (`T_100031`, with `Ring.jacobson = ⊥`). -/
@[dart_ring_fact]
theorem R_205_maximalIdeal_eq (prm : R_205.Param) : IsLocalRing.nonunitsIdeal (R_205 prm) = ⊥ :=
  nonunitsIdeal_eq_bot_of_divisionRing (R_205 prm)

end DartLean
