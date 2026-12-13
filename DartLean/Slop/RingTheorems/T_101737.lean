module

public import DartLean.Slop.FPF.ArmendarizSimpleInjective

@[expose] public section

/-! # Armendariz left FPF and CS (either side) imply right simple-injectivity

The essential CS summand of a simple right image has no torsion at the image's
right annihilator. The trace of a two-generator quotient then gives the extending
multiplier. No published source for this implication is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101737 : P_155 R ∧ P_79.left R ∧ (P_110.left R ∨ P_110.right R) → P_107.right R :=
  fun ⟨ha, hf, hc⟩ => ArmendarizFPF.right_simple_injective ha hf hc

/-- The opposite-ring form of `T_101737`. -/
theorem T_101737_left :
    P_155 R ∧ P_79.right R ∧ (P_110.left R ∨ P_110.right R) → P_107.left R :=
  fun ⟨ha, hf, hc⟩ =>
    P_107.well_defined (RingEquiv.opOp R).symm <|
      T_101737 (R := Rᵐᵒᵖ) ⟨(SymmetricRingProperty.symmetric_iff R P_155).mp ha, hf,
        hc.elim (fun h => Or.inr (P_110.right_op_of_left R h)) Or.inl⟩

end DartLean
