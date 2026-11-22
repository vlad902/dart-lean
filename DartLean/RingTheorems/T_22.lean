module

public import DartLean.RingProperties.P_5.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_22 : P_5 R → P_66.left R ∧ P_66.right R := by
  dsimp [P_5, P_66]
  intro h
  exact ⟨inferInstance, inferInstance⟩

end DartLean
