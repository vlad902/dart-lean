module

public import DartLean.Slop.Divisibility.LeftPIRCoherent

@[expose] public section

universe u

namespace DartLean

/-! # `T_101212` — left PIR ∧ right coherent ⟹ finitely generated right socle

**Citation.**  None: this project's own proof, built on the structure theory of
A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Math. 123, Springer 1970
(Ch. II, Johnson's theorems 4.1, 4.2, 4.6).  We searched DaRT's publications and the held text of
LNM 123 for coherence and found no statement of the rule.

**Proof** (`LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right`).  A right coherent left PIR
is a finite product of prime left PIRs and of rings that are left and right Artinian
(`LeftPIRCoherent.exists_decomposition`).  A prime left PIR with nonzero right socle is left
Artinian (`PIRSocleFactor.isArtinianRing_of_primary`), hence semisimple, so its right socle is
finitely generated (`LeftPIRCoherent.P_99_right_of_prime`); a right Artinian ring is right
Noetherian; finite generation of the socle passes to finite products (`MP_5_P_99`).  No
`Nontrivial` hypothesis is needed.
-/

variable {R : Type u} [Ring R]

/-- **T_101212** (matching `T_101212/LOG.yaml`, side codes `2:66 ∧ 3:87 ⟹ 3:99`): *left principal
ideal ring ∧ right coherent ⟹ finitely generated right socle.* -/
@[dart_ring_theorem]
theorem T_101212 : P_66.left R ∧ P_87.right R → P_99.right R := fun ⟨h66, h87⟩ =>
  (LeftPIRCoherent.P_89_right_and_P_94_left_and_P_99_right h66 h87).2.2

/-- The mirror of **T_101212**: *right PIR ∧ left coherent ⟹ finitely generated left socle.* -/
theorem T_101212_mirror : P_66.right R ∧ P_87.left R → P_99.left R := fun ⟨h66, h87⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_101212 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h87⟩)

end DartLean
