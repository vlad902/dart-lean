module

public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100264` — semiprime distributive rings: right Noetherian ⟺ left Noetherian

**Citation** (`T_100264/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 9.16 (3)⟺(4) (through (5): a finite product of invariant distributive
Noetherian domains).

**Strengthening.**  The tagged `T_100264` (`T_100264/LOG.yaml`): a semiprime ring distributive on both sides
and Noetherian on one side is duo on both sides and Noetherian on both sides (this is the "duo"
part of 9.16(5); the product decomposition itself is not formalized).

Proof (`DartLean/Slop/Distributive/DistributiveNoetherianDuo.lean`, left-handed): the ring is reduced
(`T_100190`, `T_224`); for a maximal left ideal `M` the locally-zero elements `H_M` form a
completely prime ideal, `R ⧸ H_M` is a left Noetherian distributive domain whose localizations at
maximal ideals are duo by `UniserialOreDuo.duo_of_uniserial_noetherian` (9.15(2)), so `R ⧸ H_M` is right duo (9.12); finitely many
`H_M` meet in `0` and are pairwise comaximal, and the Chinese remainder theorem makes `R` right
duo.  A right duo ring has every right ideal a left ideal, so left Noetherian ⟹ right
Noetherian. -/

variable {R : Type u} [Ring R]

/-- **T_100264, strengthening** (DaRT side codes `0, 1, 3 ⟹ 1, 1`): semiprime ∧ distributive (both
sides) ∧ right Noetherian ⟹ duo (both sides) ∧ Noetherian (both sides). -/
@[dart_ring_theorem]
theorem T_100264 : P_11 R ∧ (P_104.left R ∧ P_104.right R) ∧ P_64.right R →
    (P_84.left R ∧ P_84.right R) ∧ (P_64.left R ∧ P_64.right R) := by
  rintro ⟨h11, ⟨hdl, hdr⟩, hNr⟩
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp h11
  have hdl' : P_104.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hdl
  have hNl : P_64.left R := (RingProperty.left_iff_right_op R).mpr
    (DistributiveNoetherianDuo.P_64_right_of_left (R := Rᵐᵒᵖ) h11' hdr hdl' hNr)
  refine ⟨⟨(RingProperty.left_iff_right_op R).mpr
      (DistributiveNoetherianDuo.P_84_right_of_noetherian (R := Rᵐᵒᵖ) h11' hdr hdl' hNr),
    DistributiveNoetherianDuo.P_84_right_of_noetherian h11 hdl hdr hNl⟩, hNl, hNr⟩

/-- **T_100264** (DaRT side codes `0, 1: 3 ⟺ 2`): for a semiprime ring distributive on both sides,
right Noetherian ⟺ left Noetherian (Tuganbaev 9.16 (3)⟺(4)). -/
theorem T_100264_iff :
    P_11 R ∧ P_104.left R ∧ P_104.right R ∧ P_64.right R ↔ P_11 R ∧ P_104.left R ∧ P_104.right R ∧ P_64.left R :=
  and_congr_right_iff.mpr fun h_0 => and_congr_right_iff.mpr fun h_1 => and_congr_right_iff.mpr fun h_2 => have h : P_11 R ∧ P_104.left R ∧ P_104.right R := ⟨h_0, h_1, h_2⟩
    ⟨fun hN => (T_100264 ⟨h.1, ⟨h.2.1, h.2.2⟩, hN⟩).2.1,
    fun hN => DistributiveNoetherianDuo.P_64_right_of_left h.1 h.2.1 h.2.2 hN⟩

end DartLean
