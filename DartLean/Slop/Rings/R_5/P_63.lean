module

public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_5.Def

@[expose] public section

namespace DartLean

/-- **`PROP_000063` (Artinian on the left) for `RING_000005`** (`ℍ`, Hamilton's quaternions). -/
@[dart_ring_property]
theorem P_63_left_R_5 : P_63.left R_5 := by
  dsimp [P_63, R_5, RingProperty.left]
  infer_instance

/-- **`PROP_000063` (Artinian on the right) for `RING_000005`** (`ℍ`, Hamilton's quaternions). -/
@[dart_ring_property]
theorem P_63_right_R_5 : P_63.right R_5 := by
  dsimp [P_63, R_5, RingProperty.right]
  infer_instance

end DartLean
