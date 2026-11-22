module

public import DartLean.Slop.Duo.YuQuasiDuo

@[expose] public section

universe u

namespace DartLean

/-! # `T_100303` — left quasi-duo: top regular ∧ left T-nilpotent radical ⟺ left max ring

**Citation** (`T_100303/CITE.yaml`): H.-P. Yu, *On quasi-duo rings*, Glasgow Math. J. **37**
(1995), 21–31, Theorem 4.4 ((3) ⟺ (4)).

**Proof** (`DartLean/Slop/Duo/YuQuasiDuo.lean`).  `⟹`: `R ⧸ J` is regular and (Yu Cor. 2.4) reduced,
so strongly regular, hence a max ring (`T_386`), and Koifman's reduction
(`MarkovMaxPI.P_148_left_of_quotient_jacobson`) lifts this along the T-nilpotent radical.  `⟸`:
Hamsher (`T_388_mirror`) gives T-nilpotence; `R ⧸ J` is left quasi-duo, left max and reduced, so
von Neumann regular by Yu's Lemma 3.2, whose engine is Lemma 3.1 (a non-right-zero-divisor in a
left quasi-duo left max ring is left invertible), proved through the direct limit
`R ⧸ Rx → R ⧸ Rx² → ⋯`, which has no maximal submodule and so vanishes.

**Strengthening.**  None in the rule; Lemma 3.2 is proved with "reduced" in place of Yu's
`J(R) = 0` (`YuQD.isVonNeumannRegular_of_P_96_left_of_P_148_left`). -/

variable {R : Type u} [Ring R]

/-- **T_100303** (Yu, Thm 4.4): for a left quasi-duo ring, `P_31 ∧ P_97.left ⟺ P_148.left`. -/
@[dart_ring_theorem]
theorem T_100303 :
    P_96.left R ∧ (P_31 R ∧ P_97.left R) ↔ P_96.left R ∧ P_148.left R :=
  and_congr_right_iff.mpr fun hqd => YuQD.P_31_and_P_97_left_iff_P_148_left hqd

/-- Mirror of **T_100303** (right modules). -/
theorem T_100303_mirror (hqd : P_96.right R) : P_31 R ∧ P_97.right R ↔ P_148.right R := by
  rw [SymmetricRingProperty.symmetric_iff' R P_31]
  exact (and_congr_right_iff.mp (T_100303 (R := Rᵐᵒᵖ)) hqd)

end DartLean
