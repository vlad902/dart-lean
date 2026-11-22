module

public import DartLean.Slop.Injectivity.MininjectiveSemiprimary

@[expose] public section

universe u

namespace DartLean

/-! # `T_100472` — right simple-injective + ACC on right annihilators + essential right socle ⟹ QF

**Citation** (`T_100472/CITE.yaml`): Liang Shen and Jianlong Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068 (2005), Theorem 2.15: a right simple injective ring with ACC on right
annihilators in which `Sr ⊆ess R_R` is quasi-Frobenius.

Stated exactly as the entry (the semilocal hypothesis of Nicholson–Yousif Theorem 8.5 / 6.44,
`SimpleInjectiveQF.P_19_of_P_107_left_of_P_24`, is removed).  The proof
(`DartLean/Slop/Injectivity/MininjectiveSemiprimary.lean`) follows Lemma 2.11 for the regularity of `R ⧸ J`,
but replaces its appeal to Lanski's lemma by a short Camps–Dicks argument: left-regular elements
are units (`MinInjSemiprimary.P_83_left`), so `R` is semilocal; along the way it shows that
**left mininjectivity** (not simple-injectivity) with ACC on left annihilators and essential left
socle already makes `R` semiprimary (`MinInjSemiprimary.isSemiprimaryRing`). -/

variable {R : Type u} [Ring R]

/-- **T_100472, left-handed form**: left simple-injective ∧ ACC on left annihilators ∧ essential left
socle ⟹ quasi-Frobenius. -/
theorem T_100472_left : P_107.left R ∧ P_89.left R ∧ P_101.left R → P_19 R :=
  fun ⟨h107, h89, h101⟩ => MinInjSemiprimary.P_19_of_P_107_left h107 h89 h101

/-- **T_100472**: right simple-injective ∧ ACC on right annihilators ∧ essential right socle ⟹
quasi-Frobenius. -/
@[dart_ring_theorem]
theorem T_100472 : P_107.right R ∧ P_89.right R ∧ P_101.right R → P_19 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_19).mpr (T_100472_left (R := Rᵐᵒᵖ) h)

end DartLean
