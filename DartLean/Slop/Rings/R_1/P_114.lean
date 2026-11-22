module

public import DartLean.RingProperties.P_114.Def
public import DartLean.Rings.R_1.Def

@[expose] public section

namespace DartLean

/-- `ℤ` is a UFD. -/
@[dart_ring_property]
theorem P_114_R_1 : P_114 R_1 := by
  dsimp [P_114, R_1]
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, inferInstance⟩

end DartLean
