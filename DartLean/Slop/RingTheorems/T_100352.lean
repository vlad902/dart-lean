module

public import DartLean.Slop.Distributive.PrimarySerialPIR
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_66.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100352` — Asano, primary case: an Artinian primary ring is a PIR iff it is serial

**Source** (extended here, so not the rule's citation): N. C. Norton, *Generalizations of the theory of
quasi-Frobenius rings*, PhD thesis, University of Warwick (1975), Asano's theorem, p. 78 (after
K. Asano): an Artinian ring is a principal ideal ring iff it is uniserial (serial with a
decomposition into primary blocks).  For a primary ring the block decomposition is trivial.

**Generalization over the entry.**  T_100352 is two-sided: *Artinian (both sides) ∧ primary:
PIR (both sides) ⟺ serial (both sides)*.  The theorem proved here, `T_100352_left`, is one-sided:
*left Artinian ∧ primary: left PIR ⟺ left serial* (and its mirror, by applying it to `Rᵐᵒᵖ`).
This goes beyond Norton/Asano, which assume two-sided Artinian.  `→` is
`PIRSerial.P_77_left_of_isPrincipalIdealRing` (it needs no primary hypothesis); `←` is
`PrimarySerialPIR.isPrincipalIdealRing_of_P_77_left` (elementwise induction over the uniserial
summands; primary makes every simple module receive a nonzero map from each summand).  T_100352 itself
is `T_100352`.  Primary cannot be dropped: upper triangular `2 × 2` matrices over a field are
Artinian and serial but not a principal ideal ring. -/

variable {R : Type u} [Ring R]

/-- **Generalization of T_100352** (`T_100352/LOG.yaml`): a left Artinian primary ring is a left
principal ideal ring iff it is left serial. -/
@[dart_ring_theorem]
theorem T_100352 :
    P_63.left R ∧ P_28 R ∧ P_66.left R ↔ P_63.left R ∧ P_28 R ∧ P_77.left R :=
  and_congr_right_iff.mpr fun h63 => and_congr_right_iff.mpr fun h28 => by
  have _ : IsArtinianRing R := h63
  have _ : IsSemiprimaryRing R := h28.1
  constructor
  · intro h66
    have _ : IsPrincipalIdealRing R := h66
    exact PIRSerial.P_77_left_of_isPrincipalIdealRing
  · intro h77
    exact PrimarySerialPIR.isPrincipalIdealRing_of_P_77_left h28 h77

/-- **T_100352** (two-sided, Norton's thesis p. 78, Asano's theorem in the primary case): an Artinian
(both sides) primary ring is a principal ideal ring (both sides) iff it is serial (both sides). -/
theorem T_100352_iff :
    P_63.left R ∧ P_63.right R ∧ P_28 R ∧ (P_66.left R ∧ P_66.right R) ↔ P_63.left R ∧ P_63.right R ∧ P_28 R ∧ (P_77.left R ∧ P_77.right R) :=
  and_congr_right_iff.mpr fun h_0 => and_congr_right_iff.mpr fun h_1 => and_congr_right_iff.mpr fun h_2 => by
  have h : P_63.left R ∧ P_63.right R ∧ P_28 R := ⟨h_0, h_1, h_2⟩
  obtain ⟨hl, hr, h28⟩ := h
  have h28op : P_28 Rᵐᵒᵖ := P_28.symmetric h28
  rw [(and_congr_right_iff.mp (and_congr_right_iff.mp T_100352 hl) h28)]
  exact and_congr_right fun _ => (and_congr_right_iff.mp (and_congr_right_iff.mp (T_100352 (R := Rᵐᵒᵖ)) hr) h28op)

end DartLean
