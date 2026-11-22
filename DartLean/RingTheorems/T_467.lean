module

public import DartLean.RingProperties.P_23.Def
public import DartLean.RingProperties.P_111.Def
public import DartLean.RingProperties.P_65.Def
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_467 : P_111 R ∧ P_23 R → P_65.left R ∧ P_65.right R := by
  dsimp [P_23, P_111, P_65]
  rintro ⟨⟨hcomm, hD⟩, hloc⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨?h, RingProperty.right_of_isMulCommutative hcomm ?h⟩
  exact ⟨hD.toIsDomain, IsDedekindDomain.isPrincipalIdealRing R⟩

end DartLean
