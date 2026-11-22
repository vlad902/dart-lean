module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_61.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_311 : P_61 R → P_54 R := by
  dsimp [P_61, P_54]
  rintro ⟨hfield, _⟩
  exact hfield

end DartLean
