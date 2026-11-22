module

public import DartLean.Slop.Distributive.SerialSemiprimeNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_100242` — semiprime: right serial ∧ left Noetherian ⟺ left serial ∧ right Noetherian

**Citation** (`T_100242/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 11.75 (1)⟺(2).  Statement as in the entry.

**Strengthening** (`DartLean.SerialSemiprimeNoeth.serial_noetherian_hereditary`): either side also gives hereditary on both sides
(Tuganbaev's condition (3) minus the decomposition into prime factors).

The proof (`DartLean/Slop/Distributive/SerialSemiprimeNoetherian.lean`) avoids Tuganbaev's reduction to prime
rings, the `J`-adic intersection and Chatters' theorem: left serial + left nonsingular ⟹ left
semihereditary ⟹ (right coherent) right semihereditary ⟹ right serial (Warfield/Faith); left
Noetherian because each corner `eRe` is a right Noetherian two-sided chain ring, hence has
principal left ideals (Puninski 7.16), and right multiplication by a suitable nonzero
`y ∈ eₖ R eⱼ` embeds every left ideal `K ≤ R eₖ` into such a corner. -/

variable {R : Type u} [Ring R]

/-- **T_100242** (DaRT side codes `0: 3 ∧ 2 ⟺ 2 ∧ 3`): for a semiprime ring, right serial ∧ left
Noetherian ⟺ left serial ∧ right Noetherian. -/
@[dart_ring_theorem]
theorem T_100242 :
    P_11 R ∧ (P_77.right R ∧ P_64.left R) ↔ P_11 R ∧ (P_77.left R ∧ P_64.right R) :=
  and_congr_right_iff.mpr fun h11 => by
  constructor
  · rintro ⟨h77, h64⟩
    have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).mp h11
    obtain ⟨h1, h2⟩ := SerialSemiprimeNoeth.P_77_right_and_P_64_left (R := Rᵐᵒᵖ) h11' h77
      ((RingProperty.left_iff_right_op R).mp h64)
    exact ⟨(RingProperty.left_iff_right_op R).mpr h1, h2⟩
  · rintro ⟨h77, h64⟩
    exact SerialSemiprimeNoeth.P_77_right_and_P_64_left h11 h77 h64

end DartLean
