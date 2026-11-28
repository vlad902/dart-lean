module

public import DartLean.Slop.RingTheorems.T_101432.Defect

/-! # Ore conditions for a right FPF ring with regular top and left T-nilpotent radical -/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101432 : P_79.right R ∧ P_31 R ∧ P_97.left R → P_94.left R ∧ P_94.right R :=
  fun ⟨hFPF, htop, hrad⟩ => FPFRadicalOre.ore_of_left_tnilpotent hFPF htop hrad

end DartLean
