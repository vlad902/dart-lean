module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_113.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_303 : P_54 R → P_113 R := by
  dsimp [P_54]
  intro hfield
  let : Field R := hfield.toField
  exact P_113.of_field R

end DartLean
