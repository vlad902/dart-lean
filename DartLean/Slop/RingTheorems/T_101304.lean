module

public import DartLean.Slop.FPF.FPFQuasiContinuous

@[expose] public section

universe u

namespace DartLean

/-! # Right quasi-duo left FPF rings are left quasi-continuous

For disjoint left ideals, the product of their cyclic quotients is faithful. Left FPF forces
the two right annihilators to generate the unit two-sided ideal. A maximal right ideal
containing both annihilators is two-sided and contains all left multiples. The right
annihilators therefore add up to the whole ring, which gives left
quasi-continuity by the annihilator-sum criterion.

The disjoint annihilator computation for two-sided ideals is in
Faith–Page (Prop. 3.1A.2) and the criterion in Nicholson–Yousif (Thm. 6.31). No published
source is known for the deduction under the stated hypotheses.
-/

variable {R : Type u} [Ring R]

/-- A right quasi-duo left FPF ring is left quasi-continuous. -/
@[dart_ring_theorem]
theorem T_101304 :
    P_79.{u}.left R ∧ P_96.right R → P_109.left R :=
  fun ⟨h79, h96⟩ => p109_of_annSplit (FPFQuasiContinuous.annSplit_of_right_quasiDuo h79 h96)

/-- The mirrored right FPF statement. -/
theorem T_101304_mirror :
    P_79.{u}.right R ∧ P_96.left R → P_109.right R :=
  fun ⟨h79, h96⟩ => T_101304 (R := Rᵐᵒᵖ) ⟨h79, RingProperty.right_op_of_left R h96⟩

end DartLean
