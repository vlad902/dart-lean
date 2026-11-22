module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.RingProperties.P_163.Def


@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_497 : P_1 R → P_163 R := by
  dsimp [P_1, P_163]
  intro hcomm
  have := hcomm
  let : CommRing R := IsMulCommutative.instCommRing
  exact ⟨starRingOfComm⟩

end DartLean
