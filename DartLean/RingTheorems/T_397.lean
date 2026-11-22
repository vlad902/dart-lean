module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_150.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_397 : P_150 R → P_23 R := by
  dsimp [P_150, P_23]
  rintro ⟨hcomm, hhens⟩
  exact hhens.toIsLocalRing

end DartLean
