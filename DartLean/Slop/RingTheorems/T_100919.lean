module

public import DartLean.Slop.Annihilators.McCoyMinimalIdempotent
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.SimpleLeftSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100919` — directly irreducible ∧ semiprime ∧ McCoy ∧ nonzero socle ⟹ division ring

**Proof.**  Elementary; a search of the held McCoy literature found no source, so this is the
project's own argument.  A minimal left ideal `Λ` exists (nonzero left socle); semiprimeness gives
`Λ = R e` with `e` idempotent (Brauer's lemma, `exists_isIdempotentElem_of_isAtom`; Lam,
*A First Course in Noncommutative Rings*, (10.22)).  By `McCoyMinIdem.mul_comm_of_isAtom`
`e` is central, so `e = 1` (directly irreducible, `e ≠ 0`), and `R = R e` is a minimal left ideal,
hence a division ring.
-/

variable {R : Type u} [Ring R]

/-- **T_100919** (matching `T_100919/LOG.yaml`, side codes `0:38 ∧ 0:11 ∧ 2:156 ∧ 2:100 ⟹ 0:2`):
*directly irreducible ∧ semiprime ∧ left McCoy ∧ nonzero left socle ⟹ division ring.* -/
@[dart_ring_theorem]
theorem T_100919 : P_38 R ∧ P_11 R ∧ P_156.left R ∧ P_100.left R → P_2 R := by
  rintro ⟨h38, h11, h156, h100⟩
  obtain ⟨L, hL⟩ := DartLean.NonIBNSocle.exists_isAtom (R := R) h100
  obtain ⟨e, he, -, rfl⟩ := exists_isIdempotentElem_of_isAtom h11 hL
  exact McCoyMinIdem.isDivisionRing_of_isAtom h156 h38 he hL

/-- **T_100919, mirror** (`0:38 ∧ 0:11 ∧ 3:156 ∧ 3:100 ⟹ 0:2`). -/
theorem T_100919_right : P_38 R ∧ P_11 R ∧ P_156.right R ∧ P_100.right R → P_2 R := by
  rintro ⟨h38, h11, h156, h100⟩
  exact (SymmetricRingProperty.symmetric_iff R P_2).mpr
    (T_100919 (R := Rᵐᵒᵖ) ⟨P_38.symmetric h38, P_11.symmetric h11, h156, h100⟩)

end DartLean
