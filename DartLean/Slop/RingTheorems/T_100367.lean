module

public import DartLean.Slop.Socle.MaxRingSemiArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100367` — PI left semi-Artinian rings are right max rings

**Citation.**  No published source for the combined statement was identified (`citation: []`).
Ingredients: A. A. Tuganbaev, *Rings whose nonzero modules have maximal submodules*, J. Math. Sci.
109 (2002), no. 3, 1589–1640, Lemma 2.12 (left semi-Artinian ⟹ `J` right T-nilpotent; here
`T_555_mirror`); I. Kaplansky, *Rings with a polynomial identity*, Bull. Amer. Math. Soc. 54
(1948) 575–580 (a primitive PI ring is simple Artinian; `Kaplansky.P_4_of_P_74_of_P_51`);
V. T. Markov, *On B-rings with a polynomial identity*, Trudy Sem. Petrovsk. 7 (1981) 232–238
(Thm 1.4 = the second max theorem, Thm 1.5 (3) ⟹ (1), Cor. 1.8 = `T_100165`).

**Proof** (`MaxRingSA.P_148_left_of_P_51_of_P_177_left`).  Every nontrivial prime image of `R` is
left semi-Artinian, so has a minimal left ideal, which is a faithful simple module; so it is left
primitive and (PI) simple Artinian.  This is Markov's condition (3), which gives (4), so the
semiprime PI ring `R ⧸ J` is left max (Markov Lemma 2.5, `MarkovMaxPICore.coreMax`).  `J` is right
T-nilpotent (`T_555_mirror`), hence left T-nilpotent (PI, `P_97_right_iff_left_of_P_51`), so `R`
is left max (second max theorem), hence right max (`T_100165`).

**Strengthening.**  The proof gives both sides: `T_100367_left` (PI ∧ left semi-Artinian ⟹ left
max) and the mirror `T_100367_mirror`; that is DaRT-derivable from this row and `T_100165`. -/

variable {R : Type u} [Ring R]

/-- **T_100367**: a PI ring (`PROP_000051`) that is left semi-Artinian (`PROP_000177`, left) is a
right max ring (`PROP_000148`, right). -/
@[dart_ring_theorem]
theorem T_100367 : P_51 R ∧ P_177.left R → P_148.right R := fun ⟨h51, hsa⟩ =>
  MaxRingSA.P_148_right_of_P_51_of_P_177_left h51 hsa

/-- Same-side companion of **T_100367**: PI ∧ left semi-Artinian ⟹ left max. -/
theorem T_100367_left : P_51 R ∧ P_177.left R → P_148.left R := fun ⟨h51, hsa⟩ =>
  MaxRingSA.P_148_left_of_P_51_of_P_177_left h51 hsa

/-- Mirror of **T_100367**: PI ∧ right semi-Artinian ⟹ left max. -/
theorem T_100367_mirror : P_51 R ∧ P_177.right R → P_148.left R := fun ⟨h51, hsa⟩ =>
  P_148.well_defined (RingEquiv.opOp R).symm
    (T_100367 (R := Rᵐᵒᵖ) ⟨P_51.symmetric h51, hsa⟩)

end DartLean
