module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_160.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_500 : P_160 R → P_65.left R ∧ P_65.right R := by
  dsimp [P_160, P_65]
  rintro ⟨hcomm, hdom, hdvr⟩
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨hdom, hdvr.toIsPrincipalIdealRing⟩

end DartLean
