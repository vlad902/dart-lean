module

public import DartLean.Slop.Injectivity.MininjectiveArtinian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101873` — right mininjective ∧ ACC on right annihilators ∧ essential right socle ⟹ semiprimary

**Citation** (`T_101873/CITE.yaml`): Liang Shen and Jianlong Chen, *A Note on Quasi-Frobenius
Rings*, arXiv:math/0504068 (2005), Lemma 2.11: a right mininjective ring with ACC on right
annihilators in which `Sr ⊆ess R_R` is semiprimary.

Proof: `MinInjSemiprimary.isSemiprimaryRing` (Lemma 2.11, mirrored; it replaces the paper's appeal
to Lanski's lemma by a Camps–Dicks argument) applied to `Rᵐᵒᵖ`; `P_20` is left-right symmetric.

**Stronger conclusion.** The same hypotheses make `R` *left Artinian* (`T_101873_artinian` below,
via `MinInjArtinian.isArtinianRing_op_of_P_179`: N–Y Prop. 5.50 / Thm 5.52 put `l(J)` in a finite
sum of minimal left ideals, and the annihilator filtration replacing N–Y Lemma 3.30 lifts this
to `R`).  No source for that one-sided strengthening was found (N–Y Theorem 3.35 needs the
min-PF condition), so it is kept out of the cited rule. -/

variable {R : Type u} [Ring R]

/-- **T_101873, left-handed form**: left mininjective ∧ ACC on left annihilators ∧ essential left
socle ⟹ semiprimary. -/
theorem T_101873_left : P_179.left R ∧ P_89.left R ∧ P_101.left R → P_20 R :=
  fun ⟨hmi, h89, h101⟩ => MinInjSemiprimary.isSemiprimaryRing hmi h89 h101

/-- **T_101873** (`3:179 ∧ 3:89 ∧ 3:101 ⟹ 0:20`): right mininjective ∧ ACC on right annihilators ∧
essential right socle ⟹ semiprimary. -/
@[dart_ring_theorem]
theorem T_101873 : P_179.right R ∧ P_89.right R ∧ P_101.right R → P_20 R := fun h =>
  (SymmetricRingProperty.symmetric_iff' R P_20).mpr (T_101873_left (R := Rᵐᵒᵖ) h)

/-- **Strengthening of T_101873** (`3:179 ∧ 3:89 ∧ 3:101 ⟹ 2:63`, uncited): the ring is in fact
left Artinian. -/
theorem T_101873_artinian : P_179.right R ∧ P_89.right R ∧ P_101.right R → P_63.left R :=
  fun ⟨hmi, h89, h101⟩ => by
    have : IsArtinianRing Rᵐᵒᵖᵐᵒᵖ :=
      MinInjArtinian.isArtinianRing_op_of_P_179 (R := Rᵐᵒᵖ) hmi h89 h101
    exact RingEquiv.isArtinianRing (RingEquiv.opOp R).symm

end DartLean
