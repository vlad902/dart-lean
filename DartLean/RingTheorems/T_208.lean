module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_63.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_208 : P_4 R ↔ P_3 R ∧ P_63.left R := by
  dsimp [P_4, P_3, P_63]
  rfl

end DartLean
