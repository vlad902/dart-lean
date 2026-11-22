module

public import DartLean.Slop.ChainConditions.GoldieBezoutSymmetry
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_86.Def
public import DartLean.RingProperties.P_67.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100353` — semiprime two-sided Goldie: right Bezout ⟺ left Bezout

**Citation** (`T_100353/CITE.yaml`): J. C. Robson, *Rings in which finitely generated right ideals
are principal*, Proc. London Math. Soc. (3) **17** (1967) 617–628, Theorem 3.6: for a semiprime
right and left Goldie ring, every f.g. right ideal is principal iff every f.g. left ideal is.

**Strengthening.**  Each direction needs Goldie only on the side of its *conclusion*:
`T_100353_left` proves *semiprime ∧ left Goldie ∧ right Bezout ⟹ left Bezout* (and its mirror is
the other direction).  The proof (`DartLean/Slop/ChainConditions/GoldieBezoutSymmetry.lean`) is a direct
elementwise argument from Goldie's theorem and avoids Robson's route through weak Bezout rings,
Cohn's matrix lemma and the two-sided quotient ring; this one-sided form goes beyond Robson. -/

variable {R : Type u} [Ring R]

/-- **One-sided form** (beyond Robson 3.6): semiprime ∧ Goldie (left) ∧ Bezout (right) ⟹
Bezout (left). -/
@[dart_ring_theorem]
theorem T_100353 :
    P_11 R ∧ P_86.left R ∧ P_67.right R → P_67.left R :=
  fun ⟨h11, h86, hb⟩ => GoldieBezout.isBezout_of_isBezout_op h11 h86.2 h86.1 hb

/-- **T_100353** (Robson 1967, Thm 3.6): for a semiprime ring that is Goldie on both sides, Bezout on
the right ⟺ Bezout on the left. -/
theorem T_100353_iff :
    P_11 R ∧ P_86.left R ∧ P_86.right R ∧ P_67.right R ↔ P_11 R ∧ P_86.left R ∧ P_86.right R ∧ P_67.left R :=
  and_congr_right_iff.mpr fun hc0_0 => and_congr_right_iff.mpr fun hc0_1 => and_congr_right_iff.mpr fun hc0_2 => by
  have hc0 : P_11 R ∧ P_86.left R ∧ P_86.right R := ⟨hc0_0, hc0_1, hc0_2⟩
  revert hc0
  rintro ⟨h11, h86l, h86r⟩
  refine ⟨(fun _x0 _x1 _x2 => T_100353 ⟨_x0, _x1, _x2⟩) h11 h86l, fun hl => ?_⟩
  exact (fun _x0 _x1 _x2 => T_100353 (R := Rᵐᵒᵖ) ⟨_x0, _x1, _x2⟩) ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h86r
    (RingProperty.right_op_of_left R hl)

end DartLean
