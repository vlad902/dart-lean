module

public import DartLean.RingProperties.P_116.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_281 : P_111 R → P_116 R := by
  dsimp [P_111, P_116]
  rintro ⟨hcomm, hD⟩
  exact ⟨hcomm, inferInstance⟩

end DartLean
