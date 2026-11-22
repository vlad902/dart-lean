module

public import DartLean.Slop.Annihilators.McCoyMatrixUnits

@[expose] public section

universe u

namespace DartLean

/-! # `T_100699` — principal ideal ring (left) ∧ McCoy (left or right) ⟹ 2-primal

**Citation.**  A. W. Goldie, *Non-commutative principal ideal rings*, Arch. Math. **13** (1962)
213–221, Theorems A and B: a semiprime principal right ideal ring is a finite direct sum of prime
ones, each a full matrix ring `Mₙ(D)` over a domain (mirrored here to the left).  Applied to
`R ⧸ P(R)`: a factor with `n ≥ 2` has `2 × 2` matrix units, which lift modulo the nil prime radical
and kill McCoy on both sides (Camillo–Nielsen's Peirce pair); so every factor is a domain, `R ⧸ P(R)`
is reduced and `R` is 2-primal.

**Formalization** (`McCoyMatrix.P_34_of_isPrincipalIdealRing_of_P_156`).  We do not build the
matrix-ring structure.  The prime split is `PIRSemiprimeSplit.exists_prime_split` (Jategaonkar
LNM 123, II.4.9); in a prime factor with a nonzero nilpotent, the core of Goldie's Lemmas 2.4–2.5
(a primitive idempotent `e`, two independent elements of `e T`, and a regular generator of an
essential left ideal) produces `X² = 0` with `Y X` a nonzero idempotent
(`McCoyMatrix.exists_matrixUnit_of_prime`).  This pair is placed in one coordinate of
`∏ R ⧸ P j`, lifted along the Chinese-remainder map `R → ∏ R ⧸ P j` (kernel `P(R)`, nil), and
refutes McCoy (`McCoyMatrix.false_of_mul_self_eq_zero`).
-/

/-- **T_100699**: a principal left ideal ring which is left or right McCoy is 2-primal. -/
@[dart_ring_theorem]
theorem T_100699 {R : Type u} [Ring R] : P_66.left R ∧ (P_156.left R ∨ P_156.right R) → P_34 R :=
  fun ⟨hpir, hmc⟩ =>
    haveI : IsPrincipalIdealRing R := hpir
    McCoyMatrix.P_34_of_isPrincipalIdealRing_of_P_156 hmc

/-- Mirror of **T_100699**: a principal right ideal ring which is left or right McCoy is 2-primal. -/
theorem T_100699_right {R : Type u} [Ring R] :
    P_66.right R ∧ (P_156.left R ∨ P_156.right R) → P_34 R :=
  fun ⟨hpir, hmc⟩ => (SymmetricRingProperty.symmetric_iff R P_34).mpr
    (T_100699 (R := Rᵐᵒᵖ) ⟨hpir, hmc.symm.imp id (RingProperty.right_op_of_left R)⟩)

end DartLean
