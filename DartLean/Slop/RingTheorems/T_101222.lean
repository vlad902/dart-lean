module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.Divisibility.LeftPIRBezout

@[expose] public section

universe u

namespace DartLean

/-! # `T_101222` — right Bezout ∧ finite left uniform dimension ⟹ finite right uniform dimension

**Proof** (`LeftPIRBezout.P_85_right_of_isBezout_op`).  Let `x₀ R, …, x_{m-1} R` be independent
nonzero right ideals.  Right Bezout gives `x₀ R + ⋯ + x_{m-1} R = g R`; write `g = Σ xⱼ uⱼ` and
`xᵢ = g pᵢ`.  Then `xᵢ = Σⱼ xⱼ uⱼ pᵢ`, and independence gives `xⱼ uⱼ pᵢ = δᵢⱼ xᵢ`.  Hence the left
ideals `R xⱼ uⱼ` are nonzero (`xⱼ uⱼ pⱼ = xⱼ ≠ 0`) and independent (right-multiply a relation by
`pᵢ`).  So an infinite independent family of right ideals yields arbitrarily long independent
families of left ideals, against finite left uniform dimension.

Citation: none found (DaRT's publications and the held texts were searched); the rule is this
project's.
-/

variable {R : Type u} [Ring R]

/-- **T_101222** (matching `T_101222/LOG.yaml`, side codes `3:67 ∧ 2:85 ⟹ 3:85`): *right Bezout
∧ finite left uniform dimension ⟹ finite right uniform dimension.* -/
@[dart_ring_theorem]
theorem T_101222 : P_67.right R ∧ P_85.left R → P_85.right R := by
  rintro ⟨h67, h85⟩
  change IsBezout Rᵐᵒᵖ at h67
  exact LeftPIRBezout.P_85_right_of_isBezout_op h67 h85

/-- **T_101222, mirror** (side codes `2:67 ∧ 3:85 ⟹ 2:85`): `T_101222` at `Rᵐᵒᵖ`. -/
theorem T_101222_right : P_67.left R ∧ P_85.right R → P_85.left R := fun ⟨h67, h85⟩ ↦
  P_85.well_defined (RingEquiv.opOp R).symm
    (T_101222 (R := Rᵐᵒᵖ) ⟨P_67.well_defined (RingEquiv.opOp R) h67, h85⟩)

end DartLean
