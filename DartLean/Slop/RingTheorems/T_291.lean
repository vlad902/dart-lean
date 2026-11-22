module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_61.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_291 : P_54 R ∧ P_43 R → P_61 R := by
  dsimp [P_43, P_54, P_61]
  rintro ⟨hfield, hfin⟩
  refine ⟨hfield, ?_⟩
  let : Field R := hfield.toField
  have := hfin
  infer_instance

end DartLean
