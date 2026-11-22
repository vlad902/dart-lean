module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_63.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_109 : P_43 R → P_63.left R ∧ P_63.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_43, P_63]
  intro h
  exact isArtinian_of_finite

end DartLean
