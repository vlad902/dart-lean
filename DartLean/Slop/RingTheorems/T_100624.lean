module

public import DartLean.Slop.Socle.MaxRingOrthogonalIdempotents

@[expose] public section

universe u

namespace DartLean

/-! # `T_100624` — a countable simple right max ring has finite right uniform dimension

There is no literature citation: the argument is this project's, the same counting step as
T_100523/T_100524.

**Proof** (`MaxRingIND.P_85_left_of_countable_of_P_148_left`).  An infinite independent family of
one-sided ideals in a simple max ring yields an injection of `Set ℕ` into a countable set
(`MaxRingIND.exists_injective_set_of_P_148_left`), contradicting Cantor.
-/

variable {R : Type u} [Ring R]

/-- **T_100624** (side codes `0 ∧ 0 ∧ 3 ⟹ 3`): *countable ∧ simple ∧ right max ⟹ right finite uniform
dimension*. -/
@[dart_ring_theorem]
theorem T_100624 : P_149 R ∧ P_3 R ∧ P_148.right R → P_85.right R := fun ⟨hc, hs, hm⟩ =>
  P_85_right_of_P_3_of_P_149_of_P_148_right ⟨hs, hc, hm⟩

/-- Mirror of **T_100624** (side codes `0 ∧ 0 ∧ 2 ⟹ 2`). -/
theorem T_100624_left : P_149 R ∧ P_3 R ∧ P_148.left R → P_85.left R := fun ⟨hc, hs, hm⟩ =>
  P_85_left_of_P_3_of_P_149_of_P_148_left ⟨hs, hc, hm⟩

end DartLean
