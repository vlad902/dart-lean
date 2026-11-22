module

public import DartLean.Slop.FPF.FPFTopSRBezoutHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_101136` — semiprime ∧ top regular ∧ left quasi-duo ∧ right FPF ⟹ right Bezout

**Source.**  This project's own proof.

**Proof.**  Same as `T_101135` (`FPFTopSRBezout.P_67_left`): quasi-duo on either side makes the
regular ring `R ⧸ J` reduced (`FPFTopSR.mem_jacobson_of_mul_self`, via the left–right symmetry of
the Jacobson radical), and nothing else about quasi-duo is used.
-/

variable {R : Type u} [Ring R]

/-- **T_101136**: semiprime ∧ top regular ∧ left quasi-duo ∧ right FPF ⟹ right Bezout. -/
@[dart_ring_theorem]
theorem T_101136 : P_11 R ∧ P_31 R ∧ P_96.left R ∧ P_79.{u}.right R → P_67.right R :=
  fun ⟨h11, h31, h96, h79⟩ => FPFTopSRBezout.P_67_left (B := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11)
    ((SymmetricRingProperty.symmetric_iff' R P_31).mp h31)
    (Or.inr (RingProperty.right_op_of_left R h96)) h79

/-- Mirror of **T_101136**: semiprime ∧ top regular ∧ right quasi-duo ∧ left FPF ⟹ left Bezout. -/
theorem T_101136_left : P_11 R ∧ P_31 R ∧ P_96.right R ∧ P_79.{u}.left R → P_67.left R :=
  fun ⟨h11, h31, h96, h79⟩ => FPFTopSRBezout.P_67_left h11 h31 (Or.inr h96) h79

end DartLean
