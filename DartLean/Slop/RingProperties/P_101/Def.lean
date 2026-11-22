module

public import DartLean.RingProperty
public import DartLean.Slop.Socle.Socle

@[expose] public section

namespace DartLean

/-- `PROP_000101`, "essential socle": DART states it as "essential right socle", i.e.
the socle meets every nonzero ideal nontrivially.

DART records `symmetric = false`, so this is a plain `RingProperty`, stated for the
left socle per this project's convention. -/
@[dart_property]
def P_101 : RingProperty where
  toPred R := IsEssential (Ring.socle R)
  well_defined {R S} _ _ φ h := by
    intro K hK
    set e := φ.idealComapOrderIso with he
    have hKR : e K ≠ ⊥ := by
      simpa using fun hc => hK (e.injective (by simpa using hc))
    have := h (e K) hKR
    rw [← socle_comap φ, ← e.map_inf] at this
    exact fun hc => this (by rw [hc]; simp)

section

universe v w

theorem P_101_transfer {R S : Type*} [Ring R] [Ring S] (φ : R ≃+* S)
    (h : (P_101 : RingProperty).left R) : (P_101 : RingProperty).left S := by
  intro K hK
  set e := φ.idealComapOrderIso with he
  have hKR : e K ≠ ⊥ := by
    simpa using fun hc => hK (e.injective (by simpa using hc))
  have := h (e K) hKR
  rw [← socle_comap φ, ← e.map_inf] at this
  exact fun hc => this (by rw [hc]; simp)

/-- `P_101` ("essential socle") is invariant under `ULift`. -/
theorem P_101.ulift_iff : RingPropertyULifts.{v, w} P_101 P_101 := fun {R : Type v} [Ring R] =>
  ⟨fun h => P_101_transfer ULift.ringEquiv h, fun h => P_101_transfer ULift.ringEquiv.symm h⟩

end

end DartLean
