module

public import DartLean.RingProperties.P_41.Def
public import DartLean.RingProperties.P_42.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_107 : P_42 R → P_41 R := by
  dsimp [P_42, P_41]
  intro h
  infer_instance

end DartLean
