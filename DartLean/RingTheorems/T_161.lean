module

public import DartLean.RingProperties.P_4.Def
public import DartLean.RingProperties.P_5.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_161 : P_4 R → P_5 R := by
  dsimp [P_4, P_5] at ⊢
  rintro ⟨a, b⟩
  exact IsSimpleRing.instIsSemisimpleRing _

end DartLean
