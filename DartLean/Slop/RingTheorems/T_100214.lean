module

public import DartLean.Slop.PI.SemiprimePICononsingular
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.RingProperties.P_51.Def
public import DartLean.Slop.RingTheorems.T_620

@[expose] public section

universe u

namespace DartLean

/-! # `T_100214` — a semiprime PI ring is right CS iff it is Baer

**Citation** (`T_100214/CITE.yaml`): G. F. Birkenmeier, J. K. Park and S. T. Rizvi, *Extensions
of Rings and Modules*, Birkhäuser (2013), Corollary 3.3.5: a semiprime PI ring is right
extending (= right CS) iff it is left extending iff it is Baer.

**Statement vs. entry.**  Same as the entry, stated as `P_110.right R ↔ P_7 R` under `P_11 R`,
`P_51 R`.  The left-handed core `P_110_left_iff_P_7_of_P_11_of_P_51` is the mirror reading
(semiprime PI ring is left CS iff Baer).

**Status.**  Left cononsingularity of semiprime PI rings
(`DartLean.PIRowen.isLeftCononsingular`) is Martindale's Theorem 3, proved in
`SemiprimePICononsingular.lean` from Rowen's theorem (`PIRowenCenter.lean`).

Proof (left-handed core; the right-handed statement is the core on `Rᵐᵒᵖ`, all of semiprime, PI
and Baer being left–right symmetric):
* `CS ⟹ Baer`: a semiprime PI ring is left nonsingular (`T_100188`), and a left CS left
  nonsingular ring is Baer (`T_620`'s left core);
* `Baer ⟹ CS`: Chatters–Khuri (BPR Thm 3.3.1 (ii)⟹(i), `ChattersKhuri.lean`) — a Baer, left
  cononsingular ring is left CS — plus left cononsingularity of semiprime PI rings (BPR
  Prop. 3.3.2 + Thm 3.3.4; directly: Martindale 1973, Thm 3).
-/

variable {R : Type u} [Ring R]

/-- Left-handed core of **T_100214**: a semiprime PI ring is left CS iff it is Baer. -/
theorem P_110_left_iff_P_7_of_P_11_of_P_51 (h11 : P_11 R) (h51 : P_51 R) :
    P_110.left R ↔ P_7 R :=
  ⟨fun h => P_7_of_P_110_left_of_P_73_left h (T_100188 ⟨h11, h51⟩), fun h =>
    ChattersKhuri.P_110_left_of_P_7_of_isLeftCononsingular h
      (DartLean.PIRowen.isLeftCononsingular h11 h51)⟩

/-- The forward half of **T_100214**: a semiprime PI right CS ring is Baer. -/
theorem T_100214_forward (h11 : P_11 R) (h51 : P_51 R) (h110 : P_110.right R) : P_7 R :=
  T_620 ⟨T_100188_right h11 h51, h110⟩

/-- **T_100214** (Birkenmeier–Park–Rizvi, Cor. 3.3.5): a semiprime PI ring is right CS iff it is
Baer. -/
@[dart_ring_theorem]
theorem T_100214 :
    P_11 R ∧ P_51 R ∧ P_110.right R ↔ P_11 R ∧ P_51 R ∧ P_7 R :=
  and_congr_right_iff.mpr fun h11 => and_congr_right_iff.mpr fun h51 => (P_110_left_iff_P_7_of_P_11_of_P_51 (R := Rᵐᵒᵖ) (P_11.symmetric h11)
    (P_51.symmetric h51)).trans (SymmetricRingProperty.symmetric_iff' R P_7).symm

end DartLean
