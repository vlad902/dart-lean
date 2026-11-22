module

public import DartLean.RingProperties.P_127.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_298 : P_111 R → P_127 R := by
  dsimp [P_111, P_127]
  rintro ⟨hcomm, hD⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, hD.toIsDomain, ?_⟩
  exact (isIntegrallyClosed_iff_isIntegralClosure (FractionRing R)).mpr
    hD.toIsDedekindRing.toIsIntegralClosure

end DartLean
