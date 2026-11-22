module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_68.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_52 : P_68.right R ↔ P_67.right R ∧ P_8 R := by
  rw [P_8.coe_apply _, P_8.symmetric_iff R]
  dsimp [P_8, P_67, P_68]
  exact And.comm

end DartLean
