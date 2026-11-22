module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_54 : SymmetricRingProperty := .ofIsMulCommutative {
    toPred R := IsField R
    well_defined φ h := MulEquiv.isField h φ.symm.toMulEquiv
  } (fun h ↦ ⟨⟨h.mul_comm⟩⟩)

section

universe v w

/-- `P_54` (field) is invariant under `ULift`. -/
theorem P_54.ulift_iff : RingPropertyULifts.{v, w} P_54 P_54 := fun {R : Type v} [Ring R] =>
  ⟨fun h => MulEquiv.isField h ULift.ringEquiv.symm.toMulEquiv,
    fun h => MulEquiv.isField h ULift.ringEquiv.toMulEquiv⟩

end

end DartLean
