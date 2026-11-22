module

public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

namespace DartLean

/-! # `T_100372` — a right co-Hopfian ring is left and right Ore

It strengthens DaRT's `LOG_000478` (co-Hopfian on the right ⟹ Ore on the right, `T_478`) to a
two-sided conclusion.

**Proof.** A regular `s` has zero right annihilator, so co-Hopficity on the right makes `s` a
unit; then `P_94_left_right_of_forall_isUnit` gives both Ore conditions.

The statement is exactly the entry; `T_100372_mirror` is its left–right mirror (which DaRT adds
itself from `symmetric: false`). -/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_100372 : P_83.right R → P_94.left R ∧ P_94.right R := by
  intro h
  refine P_94_left_right_of_forall_isUnit fun s hs => ?_
  refine isUnit_op.mp (h (MulOpposite.op s) fun y hy => ?_)
  have : s * y.unop = 0 := MulOpposite.op_injective (by simpa using hy)
  exact MulOpposite.unop_injective ((mem_nonZeroDivisors_iff.mp hs).1 _ this)

/-- The left–right mirror of `T_100372`. -/
theorem T_100372_mirror : P_83.left R → P_94.left R ∧ P_94.right R := fun h =>
  P_94_left_right_of_forall_isUnit fun s hs => h s (mem_nonZeroDivisors_iff.mp hs).2

end DartLean
