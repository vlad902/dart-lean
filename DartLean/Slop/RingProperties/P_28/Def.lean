module

public import DartLean.RingProperty
public import DartLean.RingProperties.P_20.Def
public import DartLean.Slop.RingProperties.P_29.Def

@[expose] public section

namespace DartLean

/-- DART `PROP_000028` ("primary"): `R` is semiprimary and `R ⧸ J(R)` is simple. The two
conjuncts are `P_20` (semiprimary) and `P_29` (top simple), which supply invariance and
left/right symmetry. -/
@[dart_property]
def P_28 : SymmetricRingProperty where
  toPred R := IsSemiprimaryRing R ∧ IsSimpleRing (R ⧸ Ring.jacobson R)
  well_defined φ h := ⟨P_20.well_defined φ h.1, P_29.well_defined φ h.2⟩
  symmetric h := ⟨P_20.symmetric h.1, P_29.symmetric h.2⟩

section

universe v w

/-- `P_28` is invariant under `ULift`. -/
theorem P_28.ulift_iff : RingPropertyULifts.{v, w} P_28 P_28 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨P_20.ulift_iff.mp h1, P_29.ulift_iff.mp h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨P_20.ulift_iff.mpr h1, P_29.ulift_iff.mpr h2⟩

end

end DartLean
