module

public import DartLean.Slop.Socle.MaxRingSemiArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100368` — left semi-Artinian rings with Abelian `R ⧸ J` are right max rings

**Citation.**  No published source for the combined statement was identified (`citation: []`).
Ingredients: A. A. Tuganbaev, *Rings whose nonzero modules have maximal submodules*, J. Math. Sci.
109 (2002), no. 3, 1589–1640, Lemma 2.12 (left semi-Artinian ⟹ `J` nil and right T-nilpotent;
here `isNilpotent_of_mem_jacobson_of_semiArtinian`, `T_555_mirror`); H.-P. Yu, *On quasi-duo
rings*, Glasgow Math. J. 37 (1995), no. 1, 21–31, Cor. 2.4 (quasi-duo ⟹ `R ⧸ J` reduced);
A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002), Theorem 26.6(5) (Abelian left
semi-Artinian ⟹ right max, `T_100194`); the second max theorem (C. Faith, *Rings whose modules
have maximal submodules*, Publ. Mat. 39 (1995) 201–214, p. 203: `R` right max ⟺ `R ⧸ J` right max
and `J` right T-nilpotent).

**General form** (`MaxRingSA.P_148_right_of_P_177_left_of_abelian_quotient`, stated here as
`DartLean.MaxRingSA.P_148_right_of_P_177_left_of_abelian_quotient`): **left semi-Artinian ∧ `R ⧸ J` Abelian ⟹ right max**.  DaRT has no property
"`R ⧸ J` Abelian", so the rows instantiate it: NI (`J` is nil, so `J = Nil R` and `R ⧸ J` is
reduced) and quasi-duo on either side (`R ⧸ J` reduced, Yu).  The general form subsumes
`T_100194` (idempotents lift modulo the nil ideal `J`). -/

variable {R : Type u} [Ring R]

/-- **T_100368** (`LOG.yaml`): an NI ring (`PROP_000033`) that is left semi-Artinian
(`PROP_000177`, left) is a right max ring (`PROP_000148`, right). -/
@[dart_ring_theorem]
theorem T_100368 : P_33 R ∧ P_177.left R → P_148.right R := fun ⟨hni, hsa⟩ =>
  MaxRingSA.P_148_right_of_P_177_left_of_reducedModJ hsa
    (MaxRingSA.reducedModJ_of_P_33_of_P_177_left hni hsa)

/-- **T_100368**: right quasi-duo (`PROP_000096`, right) ∧ left semi-Artinian ⟹
right max. -/
theorem T_100368_2 : P_96.right R ∧ P_177.left R → P_148.right R := fun ⟨hqd, hsa⟩ =>
  MaxRingSA.P_148_right_of_P_177_left_of_reducedModJ hsa (MaxRingSA.reducedModJ_of_P_96_right hqd)

/-- **T_100368**: left quasi-duo (`PROP_000096`, left) ∧ left semi-Artinian ⟹
right max. -/
theorem T_100368_3 : P_96.left R ∧ P_177.left R → P_148.right R := fun ⟨hqd, hsa⟩ =>
  MaxRingSA.P_148_right_of_P_177_left_of_reducedModJ hsa (MaxRingSA.reducedModJ_of_P_96_left hqd)

end DartLean
