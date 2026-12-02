module

public import DartLean.Slop.Socle.ModuleSocle

@[expose] public section

/-! # Left multiplication on the right socle -/

namespace DartLean

open MulOpposite

variable {R : Type*} [Ring R]

/-- Left multiplication induces a ring homomorphism to endomorphisms of the right socle. -/
def rightSocleAction : R →+* Module.End Rᵐᵒᵖ (Ring.socle Rᵐᵒᵖ) where
  toFun a := ((LinearMap.mulRight Rᵐᵒᵖ (op a)).comp (Ring.socle Rᵐᵒᵖ).subtype).codRestrict
    (Ring.socle Rᵐᵒᵖ) fun x => Ideal.mul_mem_right _ _ x.property
  map_zero' := by ext x; exact mul_zero _
  map_one' := by ext x; exact mul_one _
  map_add' a b := by ext x; exact mul_add _ _ _
  map_mul' a b := by ext x; exact mul_assoc _ _ _ |>.symm

end DartLean
