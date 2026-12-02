module

public import DartLean.Slop.FPF.ArmendarizSimpleInjective

@[expose] public section

/-! # Armendariz left FPF and right CS imply right simple-injectivity

The essential CS summand of a simple right image has no torsion at the image's
right annihilator. The trace of a two-generator quotient then gives the extending
multiplier. No published source for this implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101738 : P_155 R ∧ P_79.left R ∧ P_110.right R → P_107.right R :=
  fun ⟨ha, hf, hc⟩ => ArmendarizFPF.right_simple_injective ha hf (Or.inr hc)

/-- The opposite-ring form of `T_101738`. -/
theorem T_101738_left : P_155 R ∧ P_79.right R ∧ P_110.left R → P_107.left R := by
  have h155 : P_155 R ↔ P_155 Rᵐᵒᵖ := SymmetricRingProperty.symmetric_iff R P_155
  rw [h155, RingProperty.right_iff_left_op R,
    RingProperty.left_iff_right_op R, RingProperty.left_iff_right_op R]
  exact T_101738

end DartLean
