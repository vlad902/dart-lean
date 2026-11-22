module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_23.Def

@[expose] public section

namespace DartLean

@[dart_ring_property]
theorem P_1_R_23 : P_1 R_23 := by
  dsimp [P_1, R_23]
  infer_instance

end DartLean
