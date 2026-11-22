module

public import DartLean.Slop.RingProperties.P_21.Def
public import DartLean.Slop.Rings.R_19.Def

@[expose] public section

namespace DartLean

/-- `RING_000019` (`[[ℤ, ℚ], [0, ℚ]]`) has **nilpotent Jacobson radical** (`PROP_000021`): both corner rings are
semiprimitive, so `J` is exactly the square-zero ideal of off-diagonal entries. -/
@[dart_ring_property]
theorem P_21_R_19 : P_21 R_19 := by
  dsimp [P_21]
  exact R_19_isNilpotent_jacobson


end DartLean
