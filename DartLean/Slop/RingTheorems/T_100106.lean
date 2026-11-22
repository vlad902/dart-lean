module

public import DartLean.Slop.CSContinuous.ContinuousKaschSocle
public import DartLean.Slop.QuasiFrobenius.KaschNonsingular

@[expose] public section

universe u

namespace DartLean

/-! # `T_100106` — left CS + two-sided Kasch ⟺ semiperfect + left continuous + essential left socle

**Citation** (`T_100106/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Corollary 4.13, p. 86: *`R` is left CS and left and right
Kasch iff `R` is semiperfect, left continuous and `soc(_R R)` is essential in `_R R`* (via
Theorem 4.10, Lemma 4.5 and Lemma 4.11).

**Statement vs entry.**  Same as the entry (an iff), plus its left–right mirror
`T_100106_mirror`.  The proof (`DartLean/Slop/CSContinuous/ContinuousKaschSocle.lean`) is elementwise:

* (⟹) semiperfect + left continuous is `T_100148` (`KaschCS.P_25_of_P_110_left_of_P_81_right`,
  `T_460`); essential left socle is `ContKasch.isEssential_socle_of_kasch`, which uses only
  semiperfect + left CS + left C2 + *left* Kasch (N–Y Lemma 4.5 in that form);
* (⟸) left CS is part of left continuity; two-sided Kasch is
  `ContKasch.P_81_left_of_isEssential_socle` / `P_81_right_of_isEssential_socle`
  (N–Y Lemma 4.11). -/

variable {R : Type u} [Ring R]

open ContKasch in
/-- **T_100106** (DaRT side codes `2 ∧ 1 ⟺ 0 ∧ 2 ∧ 2`): *CS (left) ∧ Kasch (both sides) ⟺
semiperfect ∧ continuous (left) ∧ essential socle (left)*. -/
@[dart_ring_theorem]
theorem T_100106 : P_110.left R ∧ P_81.left R ∧ P_81.right R ↔
    P_25 R ∧ P_92.left R ∧ P_101.left R := by
  constructor
  · rintro ⟨h110, h81, h81r⟩
    have h25 := KaschCS.P_25_of_P_110_left_of_P_81_right h110 h81r
    have h92 := T_460 ⟨h110, h81r⟩
    exact ⟨h25, h92, isEssential_socle_of_kasch (isSemiperfectRing_of_P_25 h25) h92.1 h92.2
      fun m hm => DartLean.KaschNonsingular.exists_ne_zero_mul_eq_zero_of_kasch h81 hm⟩
  · rintro ⟨h25, h92, h101⟩
    have hR := isSemiperfectRing_of_P_25 h25
    exact ⟨fun I _ => h92.1 I, P_81_left_of_isEssential_socle h92.1 h92.2 hR h101,
      P_81_right_of_isEssential_socle h92.1 h92.2 hR h101⟩

/-- The mirror of **T_100106**: *CS (right) ∧ Kasch (both sides) ⟺ semiperfect ∧ continuous (right) ∧
essential socle (right)*. -/
theorem T_100106_mirror : P_110.right R ∧ P_81.left R ∧ P_81.right R ↔
    P_25 R ∧ P_92.right R ∧ P_101.right R := by
  have hop : P_81.left R ↔ P_81.right Rᵐᵒᵖ :=
    ⟨fun h => P_81.well_defined (RingEquiv.opOp R) h,
      fun h => P_81.well_defined (RingEquiv.opOp R).symm h⟩
  have h25 := SymmetricRingProperty.symmetric_iff R P_25
  constructor
  · rintro ⟨a, b, c⟩
    obtain ⟨x, y, z⟩ := (T_100106 (R := Rᵐᵒᵖ)).mp ⟨a, c, hop.mp b⟩
    exact ⟨h25.mpr x, y, z⟩
  · rintro ⟨x, y, z⟩
    obtain ⟨a, c, b⟩ := (T_100106 (R := Rᵐᵒᵖ)).mpr ⟨h25.mp x, y, z⟩
    exact ⟨a, hop.mpr b, c⟩

end DartLean
