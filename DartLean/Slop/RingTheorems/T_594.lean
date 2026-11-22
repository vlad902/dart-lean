module

public import DartLean.Slop.Injectivity.PCI
public import DartLean.Slop.RingProperties.P_87.Def
public import DartLean.Slop.RingProperties.P_147.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- DART `LOG_000594`: *"ring is PCI ring on the right AND ring is PCI ring on the left `===>`
ring is coherent on the left."*

**Sides (mixed — as in the YAML).**  `PROP_000147` appears with side `3` ("on the right") and with
side `2` ("on the left"), and `PROP_000087` (coherent) with side `2`.  Both `P_147` and `P_87` are
plain `RingProperty`s (`symmetric = false` in DART for both), and `.right := toPred Rᵐᵒᵖ`
mechanically, so DART's side `3` is this repo's `.right` and side `2` is `.left` directly.

**Status.**  The right-PCI conjunct of the hypothesis is not used: a left PCI ring
is left Noetherian (Damiano Theorem 1, `DartLean.Damiano.thm1`) and a left Noetherian ring is left
coherent (`isLeftCoherentRing_of_isNoetherianRing` = `LOG_000011` = `T_11`).  So as an implication
this rule is subsumed by `LOG_000382` + `LOG_000011`. -/
theorem T_594_mirror : P_147.left R ∧ P_147.right R → P_87.right R := fun ⟨_, hl⟩ =>
  isLeftCoherentRing_of_isNoetherianRing (Damiano.isNoetherianRing_of_isLeftPCIRing hl)

@[dart_ring_theorem]
theorem T_594 : P_147.right R ∧ P_147.left R → P_87.left R := fun ⟨hr, hl⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_594_mirror (R := Rᵐᵒᵖ) ⟨hr, (RingProperty.left_iff_right_op R).mp hl⟩)

end DartLean
