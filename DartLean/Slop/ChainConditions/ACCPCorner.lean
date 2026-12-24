module

public import DartLean.Slop.RingProperties.P_88.Meta
public import DartLean.Slop.Framework.RingRelationMeta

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
  RingProperty.right_corner_of_MP_7 MP_7_P_88 he h

end DartLean.ACCPCorner
