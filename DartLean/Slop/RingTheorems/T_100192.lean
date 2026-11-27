module

public import DartLean.Slop.RingTheorems.T_100189

@[expose] public section

universe u

namespace DartLean

/-! # `T_100192` — a one-sided semi-Artinian right V-ring is regular and semi-Artinian on both sides

"ring is semi-Artinian on the left or right AND ring is V ring on the right ===> ring is von
Neumann regular AND ring is semi-Artinian on the right AND ring is semi-Artinian on the left"

**Citation** (`T_100192/CITE.yaml`): A. A. Tuganbaev, *Rings Close to Regular*, Kluwer (2002),
Lemma 22.3(5), p. 184 (with Lemma 22.2 and Proposition 7.14(1)).

**Statement vs entry.**  `T_100192` is the entry's row as stated.  The proof gives the general
form `regular_semiArtinian_of_vRing_of_semiArtinian`: a V-ring on *either* side that is
semi-Artinian on *either* side is von Neumann regular and semi-Artinian on both sides; it covers
both halves of `T_100192` and its mirror.  The only consequence of the V-ring hypothesis used is
that every factor ring is semiprime (`FactorSemiprime`, which is left–right symmetric).

Proof: Loewy induction (`isVonNeumannRegular_of_factorSemiprime_of_P_177_left`), then `T_100189` for the other-side semi-Artinian conclusion. -/

variable {R : Type u} [Ring R]

/-- **General form of T_100192**: V-ring on one side `∧` semi-Artinian on one side `⟹` von
Neumann regular and semi-Artinian on both sides. -/
theorem regular_semiArtinian_of_vRing_of_semiArtinian (hV : P_75.left R ∨ P_75.right R)
    (hsa : P_177.left R ∨ P_177.right R) : P_14 R ∧ P_177.right R ∧ P_177.left R := by
  have hsp : FactorSemiprime R := by
    rcases hV with h | h
    · exact factorSemiprime_of_vRing h
    · exact (factorSemiprime_of_vRing (R := Rᵐᵒᵖ) h).of_mulOpposite
  have h14 : P_14 R := by
    rcases hsa with h | h
    · exact isVonNeumannRegular_of_factorSemiprime_of_P_177_left hsp h
    · exact (SymmetricRingProperty.symmetric_iff R P_14).mpr
        (isVonNeumannRegular_of_factorSemiprime_of_P_177_left hsp.mulOpposite h)
  have hl : P_177.left R := by
    rcases hsa with h | h
    · exact h
    · exact ((and_congr_right_iff.mp T_100189_iff h14)).mp h
  exact ⟨h14, ((and_congr_right_iff.mp T_100189_iff h14)).mpr hl, hl⟩

/-- **T_100192**: semi-Artinian on the left or right `∧` right V-ring `⟹` von Neumann regular `∧`
semi-Artinian on both sides. -/
@[dart_ring_theorem]
theorem T_100192 (h : (P_177.left R ∨ P_177.right R) ∧ P_75.right R) :
    P_14 R ∧ P_177.right R ∧ P_177.left R :=
  regular_semiArtinian_of_vRing_of_semiArtinian (Or.inr h.2) h.1

end DartLean
