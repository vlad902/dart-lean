module

public import DartLean.Slop.Distributive.SerialMcCoyOre

/-! # T_101429

Left serial rings satisfying the McCoy condition on the left or on the right are left Ore.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101429 : P_77.left R ∧ (P_156.left R ∨ P_156.right R) → P_94.left R :=
  fun ⟨hs, hm⟩ => hm.elim (SerialMcCoyOre.leftOre_of_leftMcCoy hs)
    (SerialMcCoyOre.leftOre_of_rightMcCoy hs)

end DartLean
