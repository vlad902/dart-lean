module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_20.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_8 : P_63.left R ∨ P_63.right R → P_20 R := by
  dsimp [P_63, P_20]
  intro h
  rcases h
  · infer_instance
  · apply SymmetricRingProperty.symmetric_iff _ P_20 |>.mpr
    dsimp [P_20]
    infer_instance

end DartLean
