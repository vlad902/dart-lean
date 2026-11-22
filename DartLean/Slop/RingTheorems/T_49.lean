module

public import DartLean.RingProperties.P_64.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_67.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_49 : P_66.left R ↔ P_64.left R ∧ P_67.left R := by
  dsimp [P_64, P_66, P_67]
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have := h
    exact ⟨PrincipalIdealRing.isNoetherianRing, IsBezout.of_isPrincipalIdealRing R⟩
  · have := h1
    have := h2
    exact IsPrincipalIdealRing.of_isNoetherianRing_of_isBezout

end DartLean
