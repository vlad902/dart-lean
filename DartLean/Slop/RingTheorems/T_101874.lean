module

public import DartLean.Slop.Injectivity.MininjectiveArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101874` — two-sided mininjective ∧ ACC on right annihilators ∧ essential right socle ⟺ QF

**Citation** (`T_101874/CITE.yaml`): Liang Shen and Jianlong Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068 (2005), Theorem 2.13: a left and right mininjective ring with ACC on
right annihilators in which `Sr ⊆ess R_R` is quasi-Frobenius (Lemma 2.11 removes the semilocal
hypothesis of Nicholson–Yousif, *Quasi-Frobenius Rings* (2003), Theorem 3.31 / 8.5).

**Strengthened to an iff** (`variety: 1`): a QF ring is two-sided self-injective, hence two-sided
mininjective, and two-sided Artinian, hence has ACC on right annihilators and essential right
socle.

Proof of `⟹` (`MinInjArtinian.P_19_of_P_179_left`, applied to `Rᵐᵒᵖ`): a left mininjective ring
with ACC on left annihilators and essential left socle is right Artinian (Lemma 2.11 + N–Y
Prop. 5.50 / Thm 5.52 + the annihilator filtration); then right mininjectivity gives left
Artinian the same way, and Ikeda's theorem (N–Y Theorem 2.30, `P_19_of_P_179_of_isArtinianRing`)
finishes.  The paper's remark shows that none of the hypotheses can be dropped (`ℤ`; Björk's
example; a left PF ring that is not right PF). -/

variable {R : Type u} [Ring R]

/-- A QF ring is two-sided mininjective with ACC on right annihilators and essential right
socle. -/
theorem T_101874_of_P_19 (h : P_19 R) :
    P_179.left R ∧ P_179.right R ∧ P_89.right R ∧ P_101.right R := by
  have hop : P_19 Rᵐᵒᵖ := P_19.symmetric h
  have : IsArtinianRing Rᵐᵒᵖ := (T_80.mp h).1.2
  obtain ⟨h89, h101⟩ := MinInjArtinian.P_89_right_P_101_right_of_isArtinianRing_op (R := R)
  exact ⟨MinInjKasch.P_179_left_of_P_95 (pInjective_of_injective h.2),
    MinInjKasch.P_179_left_of_P_95 (R := Rᵐᵒᵖ) (pInjective_of_injective hop.2), h89, h101⟩

/-- **T_101874, left-handed form** (`1:179 ∧ 2:89 ∧ 2:101 ⟺ 0:19`). -/
theorem T_101874_left : P_179.left R ∧ P_179.right R ∧ P_89.left R ∧ P_101.left R ↔ P_19 R :=
  ⟨fun ⟨hL, hR, h89, h101⟩ => MinInjArtinian.P_19_of_P_179_left hL hR h89 h101, fun h => by
    obtain ⟨hR, hL, h89, h101⟩ := T_101874_of_P_19 (R := Rᵐᵒᵖ) (P_19.symmetric h)
    exact ⟨P_179.well_defined (RingEquiv.opOp R).symm hL, hR,
      P_89.well_defined (RingEquiv.opOp R).symm h89,
      P_101.well_defined (RingEquiv.opOp R).symm h101⟩⟩

/-- **T_101874** (`1:179 ∧ 3:89 ∧ 3:101 ⟺ 0:19`): a ring is quasi-Frobenius iff it is left and
right mininjective, has ACC on right annihilators and has essential right socle. -/
@[dart_ring_theorem]
theorem T_101874 : P_179.left R ∧ P_179.right R ∧ P_89.right R ∧ P_101.right R ↔ P_19 R :=
  ⟨fun ⟨hL, hR, h89, h101⟩ => (SymmetricRingProperty.symmetric_iff' R P_19).mpr
    (MinInjArtinian.P_19_of_P_179_left (R := Rᵐᵒᵖ) hR
      (P_179.well_defined (RingEquiv.opOp R) hL) h89 h101),
    T_101874_of_P_19⟩

end DartLean
