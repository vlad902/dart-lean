module

public import DartLean.RingProperties.P_60.Def
public import DartLean.RingProperties.P_61.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_296 : P_60 R → P_61 R := by
  dsimp [P_60, P_61]
  rintro ⟨hfield, hcz⟩
  refine ⟨hfield, ?_⟩
  let : Field R := hfield.toField
  have := hcz
  infer_instance

end DartLean
