module

public import DartLean.Slop.Annihilators.SquareFreeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101142` — quasi-continuous (L) ∧ quasi-duo (R) ⟹ McCoy (L)

**Proof.**  As `T_101141`: right quasi-duo also puts every nilpotent in `J(R)` (Yu's argument on
`Rᵐᵒᵖ`, and `J(Rᵐᵒᵖ) = J(R)ᵒᵖ`; Lam–Dugas, *Quasi-duo rings and stable range descent*, J. Pure
Appl. Algebra 195 (2005), Prop. 4.3), so a left quasi-continuous ring is square free as a left
module (`sqFree_top_of_isQC`) and hence left McCoy (`P_156_left_of_sqFree`); see
`DartLean/Slop/Annihilators/SquareFreeMcCoy.lean`.
The quasi-duo side enters only through "square-zero elements lie in `J`".  No literature source
states the rule.
-/

variable {R : Type u} [Ring R]

/-- **T_101142** (matching `T_101142/LOG.yaml`, `2:109 ∧ 3:96 ⟹ 2:156`): *a left quasi-continuous,
right quasi-duo ring is left McCoy.* -/
@[dart_ring_theorem]
theorem T_101142 : P_109.left R ∧ P_96.right R → P_156.left R := fun ⟨h109, h96⟩ =>
  SquareFreeMcCoy.P_156_left_of_P_109_left h109 (SquareFreeMcCoy.mem_jacobson_of_P_96_right h96)

/-- Mirror of **T_101142** (`3:109 ∧ 2:96 ⟹ 3:156`), applied to `Rᵐᵒᵖ`. -/
theorem T_101142_right : P_109.right R ∧ P_96.left R → P_156.right R := fun ⟨h109, h96⟩ =>
  T_101142 (R := Rᵐᵒᵖ) ⟨h109, (RingProperty.left_iff_right_op (P := P_96) R).mp h96⟩

end DartLean
