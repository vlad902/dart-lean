module

public import DartLean.RingProperties.P_173.Def

@[expose] public section

namespace DartLean

/-- `PROP_000172`, "valuation ring" (i.e. "valuation domain"): restated as `PROP_000173`
(`P_173`, plain valuation ring, no domain requirement) conjoined with `IsDomain`. Mathlib's
`ValuationRing` is `PreValuationRing` plus `[CommRing] [IsDomain]` in scope with no extra
data (`class ValuationRing (A) [CommRing A] [IsDomain A] : Prop extends PreValuationRing A`),
so this carries the same content as the old direct `ValuationRing R` formulation. -/
-- TODO Should this be ValuationRing instead though?
@[dart_property]
def P_172 : SymmetricRingProperty := .ofCommRingProperty
  (fun R ↦ P_173 R ∧ IsDomain R)
  -- TODO?
  (fun φ ⟨h1, h2⟩ ↦ ⟨P_173.well_defined φ h1, φ.isDomain_iff.mp h2⟩)

section

universe v w

/-- `P_172` is invariant under `ULift`. -/
theorem P_172.ulift_iff : RingPropertyULifts.{v, w} P_172 P_172 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hc, hp173, hdom⟩
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcR : IsMulCommutative R := ULift.ringEquiv.toMulEquiv.surjective.isMulCommutative
    let : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcR, P_173.ulift_iff.mp hp173, ULift.ringEquiv.isDomain_iff.mp hdom⟩
  · rintro ⟨hc, hp173, hdom⟩
    let : CommRing R := IsMulCommutative.instCommRing
    have hcU : IsMulCommutative (ULift.{w} R) :=
      ULift.ringEquiv.symm.toMulEquiv.surjective.isMulCommutative
    let : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcU, P_173.ulift_iff.mpr hp173, ULift.ringEquiv.symm.isDomain_iff.mp hdom⟩

end

end DartLean
