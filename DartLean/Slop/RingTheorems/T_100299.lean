module

public import DartLean.Slop.Annihilators.ReducedAnnihilator
public import DartLean.Slop.RingTheorems.T_100190
public import DartLean.Slop.RingTheorems.T_224

@[expose] public section

universe u

namespace DartLean

/-! # `T_100299` — right distributive semiprime rings: right ACC ⟺ right DCC on annihilators

**Citation** (`T_100299/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Proposition 5.15 (1)⟺(2).

**Generalization.**  The key step is `T_100299_gen` (`LOG_2.yaml`): *in a reduced ring, ACC on
right annihilators ⟺ ACC on left annihilators* (left and right annihilators coincide).  The
entry follows: either chain condition plus semiprime gives nonsingularity (`T_100190`, `LOG_120`),
right distributive + right nonsingular gives reduced (`LOG_224`), and `LOG_120` turns left ACC
into right DCC. -/

variable {R : Type u} [Ring R]

/-- **T_100299, generalization**: for a reduced ring, right ACC on annihilators ⟺ left ACC on
annihilators. -/
@[dart_ring_theorem]
theorem T_100299 :
    P_10 R ∧ P_89.right R ↔ P_10 R ∧ P_89.left R :=
  and_congr_right_iff.mpr fun hred => have : IsReduced R := hred
  ReducedAnn.P_89_left_iff_right_of_isReduced.symm

/-- **T_100299** (DaRT, given `P_104` right and `P_11`): `P_89.right ⟺ P_90.right`. -/
theorem T_100299_iff :
    P_104.right R ∧ P_11 R ∧ P_89.right R ↔ P_104.right R ∧ P_11 R ∧ P_90.right R :=
  and_congr_right_iff.mpr fun hd => and_congr_right_iff.mpr fun hs => by
  have hred : P_73.right R → P_10 R := fun h73 =>
    (SymmetricRingProperty.symmetric_iff' R P_10).mpr ((T_224 (R := Rᵐᵒᵖ)).mp ⟨hd, h73⟩).2
  constructor
  · intro h89
    exact T_120_mirror.mp (((and_congr_right_iff.mp T_100299 (hred (T_100190 ⟨hs, h89⟩).2))).mp h89)
  · intro h90
    have h89l : P_89.left R := T_120_mirror.mpr h90
    have h73 : P_73.right R := (T_100190 (R := Rᵐᵒᵖ)
      ⟨P_11.symmetric hs, (RingProperty.left_iff_right_op R).mp h89l⟩).1
    exact ((and_congr_right_iff.mp T_100299 (hred h73))).mpr h89l

end DartLean
