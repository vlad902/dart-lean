module

public import DartLean.RingProperty
public import Mathlib.RingTheory.Ideal.Maps

@[expose] public section

namespace DartLean

@[dart_property]
def P_76 : RingProperty where
  toPred R := ∀ I J : Ideal R, I ≤ J ∨ J ≤ I
  well_defined φ h I J := by
    let e := φ.idealComapOrderIso
    rcases h (e I) (e J) with hle | hle <;> simp [e.le_iff_le.mp hle]

section

universe v w

/-- The `P_76.well_defined` argument, restated heterogeneously (verbatim copy). -/
theorem P_76.transfer {R : Type*} {S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ I J : Ideal R, I ≤ J ∨ J ≤ I) : ∀ I J : Ideal S, I ≤ J ∨ J ≤ I := fun I J => by
  let e := φ.idealComapOrderIso
  rcases h (e I) (e J) with hle | hle <;> simp [e.le_iff_le.mp hle]

/-- `P_76` (uniserial ring) is invariant under `ULift`. -/
theorem P_76.ulift_iff : RingPropertyULifts.{v, w} P_76 P_76 := fun {R : Type v} [Ring R] =>
  ⟨P_76.transfer ULift.ringEquiv, P_76.transfer ULift.ringEquiv.symm⟩

end

end DartLean
