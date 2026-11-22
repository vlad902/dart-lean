module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_90.Def

@[expose] public section

namespace DartLean

@[dart_ring_property]
theorem P_1_R_90 : P_1 R_90 := by
  dsimp [P_1, R_90]
  infer_instance

end DartLean
