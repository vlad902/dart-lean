module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Rings.R_1.Def
public import DartLean.Rings.R_1.Subsets

@[expose] public section

namespace DartLean

/-- DART records `PROP_000006` (semiprimitive) as **true** for `RING_000000001`;
the Jacobson radical computation is `R_1_jacobson_eq` in the ring's `Def.lean`. -/
@[dart_ring_property]
theorem P_6_R_1 : P_6 R_1 := by
  dsimp [P_6]
  exact R_1_jacobson_eq

end DartLean
