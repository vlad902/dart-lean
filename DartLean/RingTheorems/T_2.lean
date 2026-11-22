module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_2 : P_1 R → P_94.left R ∧ P_94.right R := by
  dsimp [P_1, P_94]
  intro h
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨?h, RingProperty.right_of_isMulCommutative h ?h⟩
  exact ⟨inferInstance⟩

end DartLean
