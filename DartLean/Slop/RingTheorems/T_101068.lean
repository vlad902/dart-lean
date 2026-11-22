module

public import DartLean.Slop.RingTheorems.T_101067

@[expose] public section

universe u

namespace DartLean

/-! # `T_101068` — semiprime ∧ right FPF ∧ left co-Hopfian ⟹ von Neumann regular

**Citation.** W. D. Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (14) (1984)
1729–1750, Theorem 1.3 (the classical left quotient ring of a semiprime right FPF ring is its
regular maximal right quotient ring).

**Proof.** As for `T_101067`: the engine `SemiprimeFPFCoHopf.P_14_of_regular_isUnit` needs only
that every regular element is a unit, and a regular element has zero left annihilator, so
co-Hopfian on the other side also makes it a unit.
-/

variable {R : Type u} [Ring R]

/-- **T_101068** (`0:11 ∧ 3:79 ∧ 2:83 ⟹ 0:14`). -/
@[dart_ring_theorem]
theorem T_101068 : P_11 R ∧ P_79.{u}.right R ∧ P_83.left R → P_14 R :=
  fun ⟨h11, h79, h83⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_14).2
    (SemiprimeFPFCoHopf.P_14_of_regular_isUnit (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).1 h11) h79 fun t _ hr =>
        isUnit_unop.mp (h83 t.unop fun y hy => MulOpposite.op_injective
          (hr (MulOpposite.op y) (MulOpposite.unop_injective (by simpa using hy)))))

/-- **T_101068, mirror** (`0:11 ∧ 2:79 ∧ 3:83 ⟹ 0:14`). -/
theorem T_101068_left : P_11 R ∧ P_79.{u}.left R ∧ P_83.right R → P_14 R :=
  fun ⟨h11, h79, h83⟩ => SemiprimeFPFCoHopf.P_14_of_regular_isUnit h11 h79 fun t _ hr =>
    isUnit_op.mp (h83 (MulOpposite.op t) fun y hy => MulOpposite.unop_injective
      (hr y.unop (MulOpposite.op_injective (by simpa using hy))))

end DartLean
