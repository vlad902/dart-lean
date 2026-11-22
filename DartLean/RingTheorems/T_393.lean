module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_149.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_393 : P_43 R → P_149 R := by
  dsimp [P_43, P_149]
  intro h
  infer_instance

end DartLean
