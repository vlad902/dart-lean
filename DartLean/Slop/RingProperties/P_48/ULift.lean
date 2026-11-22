module

public import DartLean.Slop.RingProperties.P_48.Def
import DartLean.Slop.RingProperties.P_146.Def

@[expose] public section

universe v w

namespace DartLean

/-- `P_48` (semipotent) is invariant under `ULift`. -/
theorem P_48.ulift_iff : RingPropertyULifts.{v, w} P_48 P_48 := fun {R : Type v} [Ring R] =>
  ⟨DartLean.P48.of_ringEquiv ULift.ringEquiv, DartLean.P48.of_ringEquiv ULift.ringEquiv.symm⟩

end DartLean
