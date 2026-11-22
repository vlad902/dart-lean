module

public import DartLean.RingProperty
public import Mathlib.Basic.Countable.Defs

@[expose] public section

namespace DartLean

@[dart_property]
def P_149 : SymmetricRingProperty where
  toPred R := Countable R
  well_defined φ _ := Countable.of_equiv _ φ.toEquiv
  symmetric _ := Countable.of_equiv _ MulOpposite.opEquiv

section

universe v w

/-- `P_149` (countable) is invariant under `ULift`. -/
theorem P_149.ulift_iff : RingPropertyULifts.{v, w} P_149 P_149 := fun {R : Type v} [Ring R] =>
  ULift.ringEquiv.toEquiv.countable_iff

end

end DartLean
