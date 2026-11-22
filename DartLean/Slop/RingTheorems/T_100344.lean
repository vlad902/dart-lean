module

public import DartLean.Slop.ChainConditions.BezoutGoldieSemiprime
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingTheorems.T_253

@[expose] public section

universe u

namespace DartLean

/-! # `T_100344` — a right Bezout right Goldie ring is right nonsingular iff semiprime

**Citation** (`T_100344/CITE.yaml`): R. E. Johnson, *Principal right ideal rings*, Canad. J.
Math. 15 (1963) 297–301, Lemma 1.5 (with Lemmas 1.3, 1.4): for a principal right ideal ring,
`R^{rΔ} = 0` (right nonsingular) iff `R` is semiprime.

**Generalization.**  The entry has *principal right ideal ring* (`PROP_000066`) as the standing
hypothesis.  This theorem uses only right Bezout (`PROP_000067`) and right Goldie
(`PROP_000086`), both implied by right PIR (a right Noetherian ring is right Goldie).  The
semiprime ⟹ nonsingular direction only needs ACC on annihilators (`T_100046_2`); the converse
needs Bezout to make a finitely generated essential right ideal principal, finite uniform
dimension to find it, and ACC on annihilators for Johnson's Lemma 1.3.  Dropping Bezout is false
(DaRT ring table: e.g. upper triangular `T_2(F)` is right Noetherian, right nonsingular, not
semiprime). -/

variable {R : Type u} [Ring R]

/-- **T_100344 (generalized), left-handed mirror**: for a left Bezout, left Goldie ring, left
nonsingular ⟺ semiprime. -/
theorem T_100344_mirror (hb : P_67.left R) (hg : P_86.left R) : P_73.left R ↔ P_11 R :=
  ⟨fun hns => BezoutGoldieSemiprime.semiprime_of_isLeftNonsingular hb hg.1 hg.2 hns,
    fun h11 => isLeftNonsingular_of_semiprime_of_wellFoundedGT_leftAnnihilator hg.2 h11⟩

/-- **T_100344 (generalized)**: for a right Bezout, right Goldie ring, right nonsingular ⟺
semiprime.  In particular (the entry) for a principal right ideal ring. -/
@[dart_ring_theorem]
theorem T_100344 :
    P_67.right R ∧ P_86.right R ∧ P_73.right R ↔ P_67.right R ∧ P_86.right R ∧ P_11 R :=
  and_congr_right_iff.mpr fun hb => and_congr_right_iff.mpr fun hg => (T_100344_mirror (R := Rᵐᵒᵖ) hb hg).trans (SymmetricRingProperty.symmetric_iff R P_11).symm

end DartLean
