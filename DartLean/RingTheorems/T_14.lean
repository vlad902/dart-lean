module

public import DartLean.RingProperties.P_2.Def
public import DartLean.RingProperties.P_4.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_14 : P_2 R → P_4 R := by
  dsimp [P_2, P_4]
  intro h
  let := h.toDivisionRing
  exact ⟨this.isSimpleRing, inferInstance⟩

end DartLean
