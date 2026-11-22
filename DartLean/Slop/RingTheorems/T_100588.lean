module

public import DartLean.Slop.Duo.DuoTransferHelpers

@[expose] public section

universe u

namespace DartLean

/-! # `T_100588` — left duo ∧ right linearly compact ⟹ left linearly compact

**Proof (the duo trick).**  Every left ideal is two-sided, hence a right ideal with the same
underlying set. A finitely solvable system `x ≡ cᵢ mod Lᵢ` with left ideals `Lᵢ` is therefore a
finitely solvable system modulo right ideals, and right linear compactness solves it.  Lean:
`DuoTransfer.P_170_left_of_duo`.

The side pairing matters: duo and the hypothesis on the *same* side do not suffice in general
(there are ring-table clashes for the analogous same-side rows of CS and linear compactness).
No published source is known; the proof is this project's own.
-/

variable {R : Type u} [Ring R]

/-- **T_100588** (`2:84 ∧ 3:170 ⟹ 2:170`): *left duo ∧ right linearly compact ⟹ left linearly compact.*
-/
@[dart_ring_theorem]
theorem T_100588 : P_84.left R ∧ P_170.right R → P_170.left R :=
  fun ⟨hduo, h⟩ => DuoTransfer.P_170_left_of_duo hduo h

/-- Mirror of T_100588 (`3:84 ∧ 2:170 ⟹ 3:170`). -/
theorem T_100588_right : P_84.right R ∧ P_170.left R → P_170.right R :=
  fun ⟨hduo, h⟩ =>
    DuoTransfer.P_170_left_of_duo (R := Rᵐᵒᵖ) hduo ((RingProperty.left_iff_right_op R).mp h)

end DartLean
