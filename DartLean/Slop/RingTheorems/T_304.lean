module

public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_115.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_304 : P_54 R → P_115 R := by
  dsimp [P_54, P_115]
  intro hfield
  let : Field R := hfield.toField
  have hcomm : IsMulCommutative R := ⟨⟨hfield.mul_comm⟩⟩
  refine ⟨hcomm, ?_⟩
  let : CommRing R := IsMulCommutative.instCommRing
  infer_instance

end DartLean
