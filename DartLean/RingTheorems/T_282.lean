module

public import DartLean.RingProperties.P_115.Def
public import DartLean.RingProperties.P_23.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_282 : P_115 R → P_23 R := by
  dsimp [P_115, P_23]
  rintro ⟨hcomm, hreg⟩
  exact hreg.toIsLocalRing

end DartLean
