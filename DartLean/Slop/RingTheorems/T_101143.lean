module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101143` — quasi-continuous (L) ∧ NI ⟹ McCoy (L)

**Proof.**  In an NI ring a square-zero `u` has `y u` nilpotent for every `y`, so `1 + y u` is a
unit and `u ∈ J(R)`.  Hence a left quasi-continuous NI ring is square free as a left module
(`sqFree_top_of_isQC`, via Mohamed–Müller, *Continuous and Discrete Modules*, 2.8 and 2.10) and so
left McCoy (`P_156_left_of_sqFree`); see `DartLean/Slop/Annihilators/SquareFreeMcCoy.lean` and
`T_101141`.  No literature source states the rule.
-/

variable {R : Type u} [Ring R]

/-- **T_101143** (matching `T_101143/LOG.yaml`, `2:109 ∧ 0:33 ⟹ 2:156`): *a left quasi-continuous
NI ring is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101143 : P_109.left R ∧ P_33 R → P_156.left R := fun ⟨h109, h33⟩ =>
  SquareFreeMcCoy.P_156_left_of_P_109_left h109 (SquareFreeMcCoy.mem_jacobson_of_P_33 h33)

/-- Mirror of **T_101143** (`3:109 ∧ 0:33 ⟹ 3:156`), applied to `Rᵐᵒᵖ`. -/
theorem T_101143_right : P_109.right R ∧ P_33 R → P_156.right R := fun ⟨h109, h33⟩ =>
  T_101143 (R := Rᵐᵒᵖ) ⟨h109, P_33.symmetric h33⟩

end DartLean
