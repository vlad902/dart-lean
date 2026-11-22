module

public import DartLean.Slop.RingTheorems.T_100471.NoetherianPInjectiveCS

@[expose] public section

universe u

namespace DartLean

/-! # `T_100471` — right Noetherian + left CS + left P-injective ⟹ quasi-Frobenius

**Citation** (`T_100471/CITE.yaml`): Liang Shen and Jianlong Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068 (2005), Corollary 2.7 (quoting J. Chen and W. Li, *On artiness of right
CF rings*, Comm. Algebra 32 (2004), Theorem 2.21): a right Noetherian, left CS, left P-injective
ring is QF.

Stated exactly as the entry.  The proof (`DartLean/Slop/RingTheorems/T_100471/NoetherianPInjectiveCS.lean`) avoids the
paper's Lemma 2.3 / GPF / N–Y 3.31 route: `J` nilpotent (N–Y Lemma 8.6) + left continuous ⟹
semiprimary ⟹ right Artinian; left P-injectivity alone makes the dual of every simple left module
zero or simple (`NoetherianPInjectiveCS.exists_eq_mul_of_P_95`), left CS + `Sr ⊆ Sl` does the
same on the right, and Utumi's duality count finishes. -/

variable {R : Type u} [Ring R]

/-- **T_100471**: right Noetherian ∧ left CS ∧ left principally injective ⟹ quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_100471 : P_64.right R ∧ P_110.left R ∧ P_95.left R → P_19 R := fun ⟨hN, hcs, hpi⟩ =>
  NoetherianPInjectiveCS.P_19_of_P_64_right_of_P_110_left_of_P_95_left hN hcs hpi

/-- The mirror of `T_100471` (`P_19` is left–right symmetric); hence `symmetric: false`. -/
theorem T_100471_mirror : P_64.left R ∧ P_110.right R ∧ P_95.right R → P_19 R :=
  fun ⟨hN, hcs, hpi⟩ => (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (T_100471 (R := Rᵐᵒᵖ) ⟨(RingProperty.left_iff_right_op R).mp hN, hcs, hpi⟩)

end DartLean
