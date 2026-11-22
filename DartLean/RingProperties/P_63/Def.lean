module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

namespace DartLean

@[dart_property]
def P_63 : RingProperty where
  toPred R := IsArtinianRing R
  well_defined φ _ := RingEquiv.isArtinianRing φ

section

universe v w

/-- `P_63` (Artinian) is invariant under `ULift`. -/
theorem P_63.ulift_iff : RingPropertyULifts.{v, w} P_63 P_63 := fun {R : Type v} [Ring R] =>
  ⟨fun h => @RingEquiv.isArtinianRing _ _ _ _ ULift.ringEquiv h,
    fun h => @RingEquiv.isArtinianRing _ _ _ _ ULift.ringEquiv.symm h⟩

end

end DartLean
