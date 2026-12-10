module

public import DartLean.Slop.QuasiFrobenius.MininjectiveSemilocalSocle

@[expose] public section

universe u

namespace DartLean

/-! # `T_647` — semilocal ∧ two-sided mininjective ⟹ finitely generated socles

DaRT `LOG_000647` (`CITE_000759`): W. K. Nicholson and M. F. Yousif, *Quasi-Frobenius Rings*,
Cambridge Tracts in Math. 158 (2003), Theorem 5.52 and Corollary 5.53, p. 119 (DaRT `PUB_000034`).
Side codes `0:24 ∧ 1:179 ⟹ 1:99`; side `1` is read as left and right, i.e.
`P_179.left R ∧ P_179.right R` and `P_99.left R ∧ P_99.right R`.  Symmetric.

Proof: `MinInjKasch.P_99_right_of_P_179` (N-Y Prop. 5.50 / Thm 5.52 without Kasch), applied to `R`
and to `Rᵐᵒᵖ`.  Unlike `T_100805` (simple-injective), this needs both mininjectivity
hypotheses: the right socle is controlled by `P_179.left` and equals the left socle by
`P_179.right` (Theorem 2.21). -/

variable {R : Type u} [Ring R]

/-- **T_647** (`0:24 ∧ 1:179 ⟹ 1:99`). -/
@[dart_ring_theorem]
theorem T_647 : P_24 R ∧ P_179.left R ∧ P_179.right R → P_99.left R ∧ P_99.right R :=
  fun ⟨h24, hL, hR⟩ =>
    ⟨(RingProperty.left_iff_right_op R).2
      (MinInjKasch.P_99_right_of_P_179 (R := Rᵐᵒᵖ) (P_24.symmetric h24) hR
        ((RingProperty.left_iff_right_op R).1 hL)),
      MinInjKasch.P_99_right_of_P_179 h24 hL hR⟩

end DartLean
