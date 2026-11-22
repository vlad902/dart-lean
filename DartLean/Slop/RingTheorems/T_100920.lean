module

public import DartLean.Slop.Annihilators.McCoyMinimalIdempotent
public import DartLean.Slop.RingProperties.P_100.Def
public import DartLean.Slop.Socle.SimpleLeftSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_100920` — directly irreducible ∧ nonsingular ∧ McCoy ∧ nonzero socle ⟹ division ring

**Proof.**  Elementary; a search of the held McCoy literature found no source, so this is the
project's own argument.  A minimal left ideal `L` exists (nonzero left socle).  Left
nonsingularity gives an idempotent `e` with `R e` a minimal left ideal
(`McCoyMinIdem.exists_idem_of_isLeftNonsingular`: `l(y)` is not essential for `0 ≠ y ∈ L`).  By
`McCoyMinIdem.mul_comm_of_isAtom` `e` is central, so `e = 1` (directly irreducible), and `R = R e`
is a minimal left ideal, hence a division ring.
-/

variable {R : Type u} [Ring R]

/-- **T_100920** (matching `T_100920/LOG.yaml`, side codes `0:38 ∧ 2:73 ∧ 2:156 ∧ 2:100 ⟹ 0:2`):
*directly irreducible ∧ left nonsingular ∧ left McCoy ∧ nonzero left socle ⟹ division ring.* -/
@[dart_ring_theorem]
theorem T_100920 : P_38 R ∧ P_73.left R ∧ P_156.left R ∧ P_100.left R → P_2 R := by
  rintro ⟨h38, h73, h156, h100⟩
  obtain ⟨L, hL⟩ := DartLean.NonIBNSocle.exists_isAtom (R := R) h100
  obtain ⟨e, he, hat, -⟩ := McCoyMinIdem.exists_idem_of_isLeftNonsingular h73 hL
  exact McCoyMinIdem.isDivisionRing_of_isAtom h156 h38 he hat

/-- **T_100920, mirror** (`0:38 ∧ 3:73 ∧ 3:156 ∧ 3:100 ⟹ 0:2`). -/
theorem T_100920_right : P_38 R ∧ P_73.right R ∧ P_156.right R ∧ P_100.right R → P_2 R := by
  rintro ⟨h38, h73, h156, h100⟩
  exact (SymmetricRingProperty.symmetric_iff R P_2).mpr
    (T_100920 (R := Rᵐᵒᵖ) ⟨P_38.symmetric h38, h73, h156, h100⟩)

end DartLean
