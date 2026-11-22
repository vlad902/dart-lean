module

public import DartLean.Slop.Divisibility.LeftPIRCoherent

@[expose] public section

universe u

namespace DartLean

/-! # `T_101210` — left PIR ∧ right coherent ⟹ right ACC on annihilators

**Citation.**  None: this project's own proof, built on the structure theory of
A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Math. 123, Springer 1970
(Ch. II, Johnson's theorems 4.1, 4.2, 4.6).  We searched DaRT's publications and the held text of
LNM 123 for coherence and found no statement of the rule.

**Proof** (`LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right`).  A right coherent left PIR
is a finite product of prime left PIRs and of rings that are left and right Artinian
(`LeftPIRCoherent.exists_decomposition`: in a primary factor with radical `W ≠ 0`, `W = r(a)` for a
generator `a` of the last nonzero power of `W`, so `W` is a finitely generated right ideal by
coherence, and `W ⧸ W²` is a finitely generated right module over `B ⧸ W` on which regular elements
act bijectively, which forces `B ⧸ W` to equal its simple Artinian quotient ring).  A prime left
Noetherian ring embeds in its semisimple classical quotient ring (Goldie), so it has ACC on right
annihilators; a right Artinian ring is right Noetherian; ACC on right annihilators passes to finite
products.
-/

variable {R : Type u} [Ring R]

/-- **T_101210** (matching `T_101210/LOG.yaml`, side codes `2:66 ∧ 3:87 ⟹ 3:89`): *left principal
ideal ring ∧ right coherent ⟹ right ACC on annihilators.* -/
@[dart_ring_theorem]
theorem T_101210 : P_66.left R ∧ P_87.right R → P_89.right R := fun ⟨h66, h87⟩ =>
  (LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right h66 h87).1

/-- The mirror of **T_101210**: *right PIR ∧ left coherent ⟹ left ACC on annihilators.* -/
theorem T_101210_mirror : P_66.right R ∧ P_87.left R → P_89.left R := fun ⟨h66, h87⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101210 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h87⟩)

end DartLean
