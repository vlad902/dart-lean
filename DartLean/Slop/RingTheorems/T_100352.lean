module

public import DartLean.Slop.Distributive.PrimarySerialPIR
public import DartLean.RingProperties.P_66.Def
public import DartLean.Slop.RingTheorems.T_11
public import DartLean.Slop.RingTheorems.T_49
public import DartLean.Slop.RingTheorems.T_175
public import DartLean.Slop.Distributive.UniserialSemiprimary
public import DartLean.Slop.RingTheorems.T_100656

@[expose] public section

universe u

namespace DartLean

/-! # `T_100352` — Asano, primary case: a primary ring is a left PIR iff it is left serial

**Source** (extended here, so not the rule's citation): N. C. Norton, *Generalizations of the theory of
quasi-Frobenius rings*, PhD thesis, University of Warwick (1975), Asano's theorem, p. 78 (after
K. Asano): an Artinian ring is a principal ideal ring iff it is uniserial (serial with a
decomposition into primary blocks).  For a primary ring the block decomposition is trivial.

**Statement.**  *"ring is primary AND ring is principal ideal ring on the left <==> ring is primary
AND ring is serial on the left"* (`T_100352/LOG.yaml`), one-sided, which goes beyond Norton/Asano.
Their Artinian hypothesis is implied on either side: by primary ∧ left PIR (`T_100656`) and by
primary ∧ left serial (`P_63_left_of_P_77_left_of_P_20`).  `→` is `PIRSerial.P_77_left_of_isPrincipalIdealRing` (it
needs no primary hypothesis); `←` is `PrimarySerialPIR.isPrincipalIdealRing_of_P_77_left`
(elementwise induction over the uniserial summands; primary makes every simple module receive a
nonzero map from each summand).  The two-sided form is `T_100352_iff`.  Primary cannot be dropped: upper triangular `2 × 2` matrices over a field are
Artinian and serial but not a principal ideal ring. -/

variable {R : Type u} [Ring R]

/-- **T_100352** (`T_100352/LOG.yaml`): a primary ring is a left principal ideal ring iff it is
left serial. -/
@[dart_ring_theorem]
theorem T_100352 : P_28 R ∧ P_66.left R ↔ P_28 R ∧ P_77.left R :=
  and_congr_right_iff.mpr fun h28 => by
  have _ : IsSemiprimaryRing R := h28.1
  constructor
  · intro h66
    have _ : IsArtinianRing R := T_100656 ⟨h28, T_11 (T_49.mp h66).1⟩
    have _ : IsPrincipalIdealRing R := h66
    exact PIRSerial.P_77_left_of_isPrincipalIdealRing
  · intro h77
    have _ : IsArtinianRing R := P_63_left_of_P_77_left_of_P_20 ⟨h77, (T_175.mp h28).1⟩
    exact PrimarySerialPIR.isPrincipalIdealRing_of_P_77_left h28 h77

/-- **T_100352** (two-sided, Norton's thesis p. 78, Asano's theorem in the primary case): a
primary ring is a principal ideal ring (both sides) iff it is serial (both sides). -/
theorem T_100352_iff :
    P_28 R ∧ (P_66.left R ∧ P_66.right R) ↔ P_28 R ∧ (P_77.left R ∧ P_77.right R) :=
  and_congr_right_iff.mpr fun h28 => by
  have h28op : P_28 Rᵐᵒᵖ := P_28.symmetric h28
  rw [and_congr_right_iff.mp T_100352 h28]
  exact and_congr_right fun _ => and_congr_right_iff.mp (T_100352 (R := Rᵐᵒᵖ)) h28op

end DartLean
