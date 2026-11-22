module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_111.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_268 : P_111 R ∧ P_1 R → P_64.left R ∧ P_64.right R := by
  dsimp [P_1, P_111, P_64]
  rintro ⟨⟨hcomm, hD⟩, -⟩
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩ 
  exact hD.toIsDedekindRing.toIsNoetherian

end DartLean
