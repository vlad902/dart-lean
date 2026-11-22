module

public import DartLean.RingProperties.P_8.Def
public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_50 : P_65.left R ↔ P_8 R ∧ P_66.left R := by
  dsimp [P_8, P_65, P_66]
  exact Iff.rfl

end DartLean
