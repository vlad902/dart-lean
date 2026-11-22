module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Rings.R_30.Def

@[expose] public section

namespace DartLean

/-- `RING_000030` (`[[ℤ, ℤ/(2)], [0, ℤ/(2)]]`) has **nilpotent Jacobson radical** (`PROP_000021`): both corner rings are
semiprimitive, so `J` is exactly the square-zero ideal of off-diagonal entries. -/
@[dart_ring_property]
theorem P_21_R_30 : P_21 R_30 := by
  dsimp [P_21]
  exact R_30_isNilpotent_jacobson


end DartLean
