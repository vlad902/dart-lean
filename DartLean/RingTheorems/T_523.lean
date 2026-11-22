module

public import DartLean.RingProperties.P_160.Def
public import DartLean.Slop.RingProperties.P_172.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_523 : P_160 R → P_172 R := by
  dsimp [P_160, P_172, P_173]
  rintro ⟨hcomm, hdom, hdvr⟩
  exact ⟨hcomm, ⟨hcomm, inferInstance⟩, hdom⟩

end DartLean
