module

public import DartLean.Slop.Duo.DuoTransferHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100589` — left duo ∧ right finite uniform dimension ⟹ left finite uniform dimension

**Proof (the duo trick).**  An infinite independent family of nonzero left ideals consists of
two-sided ideals, so it is also an independent family of nonzero right ideals (independence is
`Lᵢ ∩ ∑_{j≠i} Lⱼ = 0`, and the sum of two-sided ideals is the same set on either side),
contradicting right finite uniform dimension.  Lean: `DuoTransfer.P_85_left_of_duo`.

The argument needs duo on the side of the conclusion; the same-side row `3:84 ∧ 3:85 ⟹ 2:85`
has no clash in DaRT's table but no proof either (the analogous same-side rows of CS and linear
compactness do clash).
No published source is known; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_100589** (`2:84 ∧ 3:85 ⟹ 2:85`): *left duo ∧ right finite uniform dimension ⟹ left finite
uniform dimension.* -/
@[dart_ring_theorem]
theorem T_100589 : P_84.left R ∧ P_85.right R → P_85.left R :=
  fun ⟨hduo, h⟩ => DuoTransfer.P_85_left_of_duo hduo h

/-- Mirror of T_100589 (`3:84 ∧ 2:85 ⟹ 3:85`). -/
theorem T_100589_right : P_84.right R ∧ P_85.left R → P_85.right R :=
  fun ⟨hduo, h⟩ =>
    DuoTransfer.P_85_left_of_duo (R := Rᵐᵒᵖ) hduo ((RingProperty.left_iff_right_op R).mp h)

end DartLean
