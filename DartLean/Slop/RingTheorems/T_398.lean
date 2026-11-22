module

public import DartLean.RingProperties.P_55.Def
public import DartLean.RingProperties.P_61.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_398 : P_55 R → P_61 R := by
  dsimp [P_55, P_61]
  rintro ⟨hfield, halg⟩
  refine ⟨hfield, ?_⟩
  let : Field R := hfield.toField
  have := halg
  infer_instance

end DartLean
