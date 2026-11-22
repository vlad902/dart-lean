module

public import DartLean.RingProperty

@[expose] public section

namespace DartLean

@[dart_property]
def P_151 : SymmetricRingProperty where
  toPred R := ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x
  well_defined φ h y := by
    obtain ⟨n, hn, heq⟩ := h (φ.symm y)
    exact ⟨n, hn, by simpa using congrArg φ heq⟩
  symmetric h y := by
    obtain ⟨n, hn, heq⟩ := h y.unop
    exact ⟨n, hn, MulOpposite.unop_injective (by simpa)⟩

section

universe v w

/-- Heterogeneous transfer of `P_151`'s predicate along a ring isomorphism. -/
theorem P151.of_ringEquiv {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : ∀ x : R, ∃ n : ℕ, 1 < n ∧ x ^ n = x) : ∀ y : S, ∃ n : ℕ, 1 < n ∧ y ^ n = y := fun y => by
  obtain ⟨n, hn, heq⟩ := h (φ.symm y)
  exact ⟨n, hn, by simpa using congrArg φ heq⟩

/-- `P_151` is invariant under `ULift`. -/
theorem P_151.ulift_iff : RingPropertyULifts.{v, w} P_151 P_151 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P151.of_ringEquiv ULift.ringEquiv h, fun h => P151.of_ringEquiv ULift.ringEquiv.symm h⟩

end

end DartLean
