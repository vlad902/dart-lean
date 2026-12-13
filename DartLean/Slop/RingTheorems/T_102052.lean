module

public import DartLean.Slop.Divisibility.CompactChainOre
public import DartLean.Slop.Divisibility.CompactBezoutMatrixOre

@[expose] public section

/-! # Left Bézout and right linearly compact rings are right Ore

Right linear compactness gives semiperfectness. The matrix block reduction of
Warfield, *Serial rings and finitely presented modules*, Theorem 1.14, leaves
local left chain corners, which inherit right linear compactness. In each
corner the classical left quotient is left chain, and a least-obstruction
argument in its radical gives right Ore. Regular matrices become units in the
classical quotient of their coefficient ring, so clearing denominators lifts
the result through each matrix block.

The crossed Ore implication is proved here; the block reduction is Warfield's.
-/

namespace DartLean

/-- A left Bézout ring that is right linearly compact is right Ore. -/
@[dart_ring_theorem]
theorem T_102052 {R : Type*} [Ring R] : P_67.left R ∧ P_170.right R → P_94.right R :=
  fun ⟨hB, hLC⟩ => CompactChainOre.rightOre_of_bezout CompactChainOre.rightOre_of_chain hB hLC

/-- A right Bézout ring that is left linearly compact is left Ore. -/
theorem T_102052_left {R : Type*} [Ring R] : P_67.right R ∧ P_170.left R → P_94.left R :=
  fun ⟨hB, hLC⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_102052 (R := Rᵐᵒᵖ) ⟨hB, (RingProperty.left_iff_right_op R).mp hLC⟩)

end DartLean
