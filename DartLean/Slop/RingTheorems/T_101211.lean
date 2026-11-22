module

public import DartLean.Slop.Divisibility.LeftPIRCoherent

@[expose] public section

universe u

namespace DartLean

/-! # `T_101211` — left PIR ∧ right coherent ⟹ left Ore

**Citation.**  None: this project's own proof, built on the structure theory of
A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Math. 123, Springer 1970
(Ch. II, Johnson's theorems 4.1, 4.2, 4.6).  We searched DaRT's publications and the held text of
LNM 123 for coherence and found no statement of the rule.

**Proof** (`LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right`).  A right coherent left PIR
is a finite product of prime left PIRs and of rings that are left and right Artinian
(`LeftPIRCoherent.exists_decomposition`).  A prime left Noetherian ring is left Ore (Goldie,
`GoldieQuotient.oreSet`); in a left Artinian ring regular elements are units, so the Ore condition
is trivial; the left Ore condition passes to products (`MP_5_P_94`).  This answers the earlier
question whether a left PIR that is not left Ore can be right coherent (it cannot).  No
`Nontrivial` hypothesis is needed.
-/

variable {R : Type u} [Ring R]

/-- **T_101211** (matching `T_101211/LOG.yaml`, side codes `2:66 ∧ 3:87 ⟹ 2:94`): *left principal
ideal ring ∧ right coherent ⟹ left Ore.* -/
@[dart_ring_theorem]
theorem T_101211 : P_66.left R ∧ P_87.right R → P_94.left R := fun ⟨h66, h87⟩ =>
  (LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right h66 h87).2.1

/-- The mirror of **T_101211**: *right PIR ∧ left coherent ⟹ right Ore.* -/
theorem T_101211_mirror : P_66.right R ∧ P_87.left R → P_94.right R := fun ⟨h66, h87⟩ =>
  (RingProperty.right_iff_left_op R).mpr
    (T_101211 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h87⟩)

end DartLean
