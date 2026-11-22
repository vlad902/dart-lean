module

public import DartLean.Slop.CSContinuous.KaschCSSemiperfect

@[expose] public section

universe u

namespace DartLean

/-! # `T_100148` — a right Kasch, left CS ring is semiperfect and left continuous

**Citation** (`T_100148/CITE.yaml`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 4.10, p. 84 (⟹ direction, without the socle
clause): a left CS, right Kasch ring is semiperfect and left continuous.

**Statement vs entry.**  Same as the entry, proved on both sides.  Left continuity is `T_460`
(right Kasch ⟹ left C2).  Semiperfectness is
`KaschCS.P_25_of_P_110_left_of_P_81_right` (`DartLean/Slop/CSContinuous/KaschCSSemiperfect.lean`): for each
maximal right ideal `T`, `l(T) ≠ 0` is essential in `R e` with `e` a local idempotent, `e ∉ T`; so
`R/J` is semisimple, and `R` is semipotent, so idempotents lift. -/

variable {R : Type u} [Ring R]

/-- **T_100148** (DaRT side codes `2 ∧ 3 ⟹ 0 ∧ 2`): *CS (left) ∧ Kasch (right) ⟹ semiperfect ∧
continuous (left)*. -/
@[dart_ring_theorem]
theorem T_100148 : P_110.left R ∧ P_81.right R → P_25 R ∧ P_92.left R := fun h =>
  ⟨KaschCS.P_25_of_P_110_left_of_P_81_right h.1 h.2, T_460 h⟩

/-- The mirror of **T_100148**: *CS (right) ∧ Kasch (left) ⟹ semiperfect ∧ continuous (right)*. -/
theorem T_100148_mirror : P_110.right R ∧ P_81.left R → P_25 R ∧ P_92.right R := by
  rintro ⟨h110, h81⟩
  have h81' : P_81.right Rᵐᵒᵖ := P_81.well_defined (RingEquiv.opOp R) h81
  obtain ⟨h25, h92⟩ := T_100148 (R := Rᵐᵒᵖ) ⟨h110, h81'⟩
  exact ⟨(SymmetricRingProperty.symmetric_iff R P_25).mpr h25, h92⟩

end DartLean
