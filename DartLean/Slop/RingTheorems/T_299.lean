module

public import DartLean.RingProperties.P_65.Def
public import DartLean.RingProperties.P_113.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_299 : P_113 R ∧ P_1 R → P_65.left R ∧ P_65.right R := by
  dsimp [P_1, P_113, P_65]
  rintro ⟨⟨hcomm, h, -⟩, -⟩
  let : CommRing R := IsMulCommutative.instCommRing
  let : EuclideanDomain R := h.toEuclideanDomain
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨inferInstance, EuclideanDomain.instIsPrincipalIdealRing⟩

end DartLean
