module

public import DartLean.Slop.Distributive.DistributiveNoetherianDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100307` — semiprime right Noetherian: right distributive ∧ finite left uniform dimension ⟺ distributive

**Citation** (`T_100307/CITE.yaml`): A. A. Tuganbaev, *Semidistributive Modules and Rings*,
Kluwer (1998), Theorem 9.16 (1)⟺(3).  Statement as in the entry.

(⟸) needs neither semiprimeness nor right distributivity: left distributive + right Noetherian
(DCC on left annihilators) gives finite left uniform dimension (Tuganbaev 5.14(5),
`DistributiveUniform`).  (⟹): the ring is reduced and, by the argument of `T_100264` with the
right Ore condition of the domains `R ⧸ H_M` now coming from finite left uniform dimension (Lam's
independent family `t xⁱ y`), left duo; left duo + right distributive ⟹ left distributive
(`T_100244_gen`).  See `DartLean/Slop/Distributive/DistributiveNoetherianDuo.lean`. -/

variable {R : Type u} [Ring R]

/-- **T_100307** (DaRT side codes `0, 3: 3, 2 ⟺ 1`): for a semiprime right Noetherian ring, right
distributive ∧ finite left uniform dimension ⟺ distributive on both sides. -/
@[dart_ring_theorem]
theorem T_100307 :
    P_11 R ∧ P_64.right R ∧ (P_104.right R ∧ P_85.left R) ↔ P_11 R ∧ P_64.right R ∧ (P_104.left R ∧ P_104.right R) :=
  and_congr_right_iff.mpr fun h_0 => and_congr_right_iff.mpr fun h_1 => by
  have h : P_11 R ∧ P_64.right R := ⟨h_0, h_1⟩
  constructor
  · rintro ⟨hdr, hu⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr
      (DistributiveNoetherianDuo.P_104_right_of_findim (R := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_11).mp h.1) h.2 hdr
        ((RingProperty.left_iff_right_op R).mp hu)), hdr⟩
  · rintro ⟨hdl, hdr⟩
    exact ⟨hdr, DistributiveNoetherianDuo.P_85_left_of_noetherian_right h.2 hdl⟩

end DartLean
