module

public import DartLean.Slop.QuasiFrobenius.MininjectiveKasch

@[expose] public section

universe u

namespace DartLean

/-! # `T_646` — semilocal, two-sided mininjective, right Kasch ⟹ left Kasch

DaRT `LOG_000646` (`CITE_000758`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Lemma 5.49 (DaRT `PUB_000034`).  Side codes
`0:24 ∧ 1:179 ∧ 3:81 ⟹ 2:81`; side `1` ("left and right") is the conjunction
`P_179.left R ∧ P_179.right R`.  Not symmetric, so the engine also applies the left mirror
`T_646_left`.  Proof: `MinInjKasch.P_81_right_of_P_179` (counting annihilator types) on `Rᵐᵒᵖ`;
it subsumes `T_100152`. -/

variable {R : Type u} [Ring R]

/-- **T_646** (`0:24 ∧ 1:179 ∧ 3:81 ⟹ 2:81`). -/
@[dart_ring_theorem]
theorem T_646 : P_24 R ∧ P_179.left R ∧ P_179.right R ∧ P_81.right R → P_81.left R :=
  fun ⟨h24, hL, hR, h81⟩ => (RingProperty.left_iff_right_op R).2
    (MinInjKasch.P_81_right_of_P_179 (R := Rᵐᵒᵖ) hR ((RingProperty.left_iff_right_op R).1 hL)
      h81 (P_24.symmetric h24))

/-- **T_646, mirror** (`0:24 ∧ 1:179 ∧ 2:81 ⟹ 3:81`). -/
theorem T_646_left : P_24 R ∧ P_179.left R ∧ P_179.right R ∧ P_81.left R → P_81.right R :=
  fun ⟨h24, hL, hR, h81⟩ => MinInjKasch.P_81_right_of_P_179 hL hR h81 h24

end DartLean
