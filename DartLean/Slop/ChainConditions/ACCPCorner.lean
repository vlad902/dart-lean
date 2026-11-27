module

public import DartLean.Slop.FPF.StronglyRegularFPF
public import DartLean.Slop.RingProperties.P_88.Meta

@[expose] public section

universe u

/-! # Right ACCP passes to corners

`ACCPCorner.P_88_right_corner`: if `R` has ACC on principal right ideals, so does every corner
`e R e`, via `MP_7_P_88` for `Rᵐᵒᵖ` and `(e R e)ᵐᵒᵖ ≃ (op e) Rᵐᵒᵖ (op e)`.
-/

namespace DartLean.ACCPCorner

open MulOpposite

variable {R : Type u} [Ring R]

/-- Right ACCP passes to every corner. -/
theorem P_88_right_corner {e : R} (he : IsIdempotentElem e) (h : P_88.right R) :
    P_88.right he.Corner :=
  have he' : IsIdempotentElem (op e) := by rw [IsIdempotentElem, ← op_mul, he.eq]
  P_88.well_defined (opCornerEquiv' he he').symm (MP_7_P_88 he' h)

end DartLean.ACCPCorner
