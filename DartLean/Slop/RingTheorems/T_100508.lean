module

public import DartLean.Slop.RingTheorems.T_100507
public import DartLean.Slop.RingProperties.P_147.Def
public import DartLean.RingProperties.P_5.Def
public import DartLean.Slop.Injectivity.PCI

@[expose] public section

universe u

namespace DartLean

/-! # `T_100508` — a PCI ring (on either side) has finitely generated socle on both sides

**Citation.** The PCI structure theorem: C. Faith, *When are proper cyclics injective?*, Pacific
J. Math. 45 (1973) 97-112, with R. F. Damiano, *A right PCI ring is right Noetherian*, Proc. AMS
77 (1979) 11-14, Theorem 1: a right PCI ring is semisimple or a simple (Noetherian Ore) domain.
In Lean this is `Damiano.thm1` (left-handed).  Both alternatives give a finitely generated socle
on each side: a semisimple ring is its own socle, and a simple ring is handled by `T_100507`.

**Strengthening.** One might propose "right PCI ⟹ left f.g. socle" (with its mirror).  The row
proved here is "PCI on the left **or** the right ⟹ f.g. socle on the left **and** the right"
(side codes `4 ⟹ 1`), which contains all four one-sided combinations. -/

variable {R : Type u} [Ring R]

/-- A left PCI ring has finitely generated socle on both sides. -/
theorem P_99_left_right_of_P_147_left (h : P_147.left R) : P_99.left R ∧ P_99.right R := by
  rcases Damiano.thm1 h with hss | ⟨-, hsimp, -, -⟩
  · have : IsSemisimpleRing Rᵐᵒᵖ := P_5.symmetric hss
    exact ⟨P_99_of_isSemisimpleRing, P_99_of_isSemisimpleRing (R := Rᵐᵒᵖ)⟩
  · exact T_100507 hsimp

/-- **T_100508** (DaRT side codes `4 ⟹ 1`): a ring that is PCI on the left or on the right has
finitely generated socle on the left and on the right. -/
@[dart_ring_theorem]
theorem T_100508 (h : P_147.left R ∨ P_147.right R) : P_99.left R ∧ P_99.right R := by
  rcases h with hl | hr
  · exact P_99_left_right_of_P_147_left hl
  · obtain ⟨hl', hr'⟩ := P_99_left_right_of_P_147_left (R := Rᵐᵒᵖ) hr
    exact ⟨(RingProperty.left_iff_right_op R).mpr hr', hl'⟩

end DartLean
