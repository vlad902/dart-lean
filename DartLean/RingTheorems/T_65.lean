module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_10.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_65 : P_8 R → P_10 R := by
  dsimp [P_8, P_10]
  intro h
  infer_instance

end DartLean
