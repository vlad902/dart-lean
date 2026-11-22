module

public import DartLean.Slop.RingTheorems.T_100175.ChainRingAnnihilator
public import DartLean.Slop.Distributive.SerialAnnihilator
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingProperties.P_77.Def
public import DartLean.Slop.RingProperties.P_90.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100175` — serial ∧ ACC on right annihilators ⟹ DCC on right annihilators

**Citation** (`T_100175/CITE.yaml`): G. Puninski, *Serial Rings*, Kluwer (2001), Corollary 5.4
(p. 56; announced in the remark after Lemma 4.25, p. 51): a serial ring with ACC on right
annihilators has ACC on left annihilators (= DCC on right annihilators).

**Proof.**  Not Puninski's: his route goes through the Artinian classical quotient ring
(Prop. 4.23 / 5.3, the localization theory of ch. 4).  Here `T_100175` is proved elementarily in
`DartLean/Slop/Distributive/SerialAnnihilator.lean` (`SerialAnn.P_89_left_of_serial`): ACC on right annihilators makes
the right singular ideal nilpotent (Mewborn–Winton), and an induction on the columns of the
Peirce decomposition (rows `fᵢR` and columns `Rxₗ` uniserial) bounds every strictly ascending
chain of left annihilators by the nilpotency index; then `T_120_mirror` turns ACC on left
annihilators into DCC on right annihilators.  Same statement as the entry (no generalization).

The **chain-ring case** `T_100175_uniserial` (uniserial on both sides) is kept as the special case
proved first, in `DartLean/Slop/RingTheorems/T_100175/ChainRingAnnihilator.lean`. -/

variable {R : Type u} [Ring R]

/-- Chain-ring case of **T_100175**: uniserial (both sides) ∧ ACC on right annihilators ⟹ DCC on
right annihilators. -/
theorem T_100175_uniserial : P_76.left R ∧ P_76.right R ∧ P_89.right R → P_90.right R := by
  rintro ⟨hl, hr, h89⟩
  have hl' : P_76.right Rᵐᵒᵖ := (RingProperty.left_iff_right_op R).mp hl
  exact (T_120 (R := Rᵐᵒᵖ)).mp (ChainRingAnn.P_89_right_of_chain hr hl' h89)

/-- **T_100175** (DaRT side codes `1 ∧ 3 ⟹ 3`): serial (both sides) ∧ ACC on right annihilators ⟹
DCC on right annihilators. -/
@[dart_ring_theorem]
theorem T_100175 : P_77.left R ∧ P_77.right R ∧ P_89.right R → P_90.right R :=
  fun ⟨hl, hr, h89⟩ => T_120_mirror.mp (SerialAnn.P_89_left_of_serial hl hr h89)

end DartLean
