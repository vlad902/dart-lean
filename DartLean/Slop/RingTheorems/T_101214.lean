module

public import DartLean.Slop.Divisibility.LeftPIRCoherent

@[expose] public section

universe u

namespace DartLean

/-! # `T_101214` — left PIR ∧ right coherent ∧ directly irreducible ∧ ¬prime ⟹ Artinian (L, R)

**Citation.**  None: this project's own proof, built on the structure theory of
A. V. Jategaonkar, *Left Principal Ideal Rings*, Lecture Notes in Math. 123, Springer 1970
(Ch. II, Johnson's theorems 4.1, 4.2, 4.6).  We searched DaRT's publications and the held text of
LNM 123 for coherence and found no statement of the rule.

**Proof** (`LeftPIRCoherent.isArtinianRing_of_directlyIrreducible`).  A right coherent left PIR
is a finite product of prime left PIRs and of rings that are left and right Artinian
(`LeftPIRCoherent.exists_decomposition`).  The central idempotents of the product are `0` or `1`,
so exactly one factor is nonzero and the ring is isomorphic to it; it is not prime, so it is
Artinian on both sides.  The core is (`LeftPIRCoherent.isArtinianRing_of_primary`):
a primary right coherent left PIR `B` with nonzero nilpotent radical `W` has `W = r(a)` finitely
generated on the right, `B ⧸ W` equal to its simple Artinian quotient ring, hence is semiprimary
with a finitely generated Jacobson radical on both sides.  `Nontrivial` is implied by `¬ prime`.
-/

variable {R : Type u} [Ring R]

/-- **T_101214** (matching `T_101214/LOG.yaml`, side codes
`2:66 ∧ 3:87 ∧ 0:38 ∧ ¬0:9 ⟹ 2:63 ∧ 3:63`): *left principal ideal ring ∧ right coherent ∧ directly
irreducible ∧ not prime ⟹ left and right Artinian.* -/
@[dart_ring_theorem]
theorem T_101214 : P_66.left R ∧ P_87.right R ∧ P_38 R ∧ ¬ P_9 R → P_63.left R ∧ P_63.right R :=
  fun ⟨h66, h87, h38, h9⟩ =>
    LeftPIRCoherent.isArtinianRing_of_directlyIrreducible h66 h87 h38 h9

/-- The mirror of **T_101214**: *right PIR ∧ left coherent ∧ directly irreducible ∧ not prime ⟹
left and right Artinian.* -/
theorem T_101214_mirror : P_66.right R ∧ P_87.left R ∧ P_38 R ∧ ¬ P_9 R →
    P_63.left R ∧ P_63.right R := fun ⟨h66, h87, h38, h9⟩ => by
  obtain ⟨h1, h2⟩ := T_101214 (R := Rᵐᵒᵖ) ⟨h66, RingProperty.right_op_of_left R h87,
    P_38.symmetric h38, fun h => h9 ((SymmetricRingProperty.symmetric_iff' R P_9).mpr h)⟩
  exact ⟨(RingProperty.left_iff_right_op R).mpr h2, h1⟩

end DartLean
