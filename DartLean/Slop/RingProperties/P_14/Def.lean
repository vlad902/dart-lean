module

public import DartLean.RingProperty
public import DartLean.Slop.Regular.VonNeumannRegular

@[expose] public section

namespace DartLean

/-- DART's `PROP_000014`, "von Neumann regular": for every `x` there exists `y` with
`x = x * y * x`. -/
@[dart_property]
def P_14 : SymmetricRingProperty where
  toPred R := IsVonNeumannRegular R
  well_defined {R S} _ _ φ h z := by
    obtain ⟨y, hy⟩ := h (φ.symm z)
    refine ⟨φ y, ?_⟩
    simpa using congrArg φ hy
  symmetric {R} _ h a := by
    obtain ⟨y, hy⟩ := h a.unop
    refine ⟨MulOpposite.op y, MulOpposite.unop_injective ?_⟩
    simpa [mul_assoc] using hy

section

universe v w

private theorem P_14.transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : IsVonNeumannRegular R) : IsVonNeumannRegular S := fun z => by
  obtain ⟨y, hy⟩ := h (φ.symm z)
  refine ⟨φ y, ?_⟩
  simpa using congrArg φ hy

/-- `P_14` ("von Neumann regular") is invariant under `ULift`. -/
theorem P_14.ulift_iff : RingPropertyULifts.{v, w} P_14 P_14 := fun {R : Type v} [Ring R] =>
  ⟨P_14.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R),
   P_14.transfer (ULift.ringEquiv : ULift.{w} R ≃+* R).symm⟩

end

end DartLean
