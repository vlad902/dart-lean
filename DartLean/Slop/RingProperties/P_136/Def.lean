module

public import DartLean.Slop.RingProperties.P_135.Def

@[expose] public section

namespace DartLean

universe u

/-- `PROP_000136` — **excellent**: `R` is quasi-excellent (`PROP_000135`) and universally
catenary (`PROP_000132`).

Both halves are spelled with exactly the pieces the properties they name use — `IsGrothendieckRing`
from `P_133` and `IsJ2` from `P_134` (which is what `P_135` is), and `IsUniversallyCatenaryRing`
from `P_132` — so `P_136 R` unfolds to exactly `P_135 R ∧ P_132 R` modulo the shared
`IsMulCommutative` witness, and `LOG_000357` is definitional here just as it is in DART
(see `T_357`).

`P_131` builds the catenary notion on `Order.LTSeries`/`CovBy`.

`well_defined` is the three component transports `DartLean.IsGrothendieckRing.of_ringEquiv'`,
`IsJ2.of_ringEquiv` and `IsUniversallyCatenaryRing.of_ringEquiv`.

DART marks this property `commutative_only` and `symmetric`. -/
@[dart_property]
def P_136 : SymmetricRingProperty.{u} := .ofCommRingProperty
  (fun R ↦ (IsGrothendieckRing R ∧ IsJ2 R) ∧ IsUniversallyCatenaryRing R)
  (fun φ h ↦ ⟨⟨DartLean.IsGrothendieckRing.of_ringEquiv' φ h.1.1, h.1.2.of_ringEquiv φ⟩, h.2.of_ringEquiv φ⟩)

/-- Excellent implies quasi-excellent — the first conjunct of `P_136 R` is literally
`P_135 R`. -/
theorem P_136_imp_P_135 {R : Type u} [Ring R] (h : P_136 R) : P_135 R :=
  ⟨h.1, h.2.1.1, h.2.1.2⟩

section

universe v w

/-- `P_136` is invariant under `ULift`: combine the three components' universe transports
(`IsGrothendieckRing.of_ringEquiv'`, `P_134_mp`/`P_134_mpr`, `P_132_mp`/`P_132_mpr`). -/
theorem P_136.ulift_iff : RingPropertyULifts.{v, w} P_136 P_136 := fun {R : Type v} [Ring R] => by
  constructor
  · rintro ⟨hcomm, ⟨hG, hJ⟩, hC⟩
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    have hcommR : IsMulCommutative R := isMulCommutative_ulift_iff.mp hcomm
    let _ : CommRing R := IsMulCommutative.instCommRing
    exact ⟨hcommR, ⟨hG.of_ringEquiv' ULift.ringEquiv, P_134_mp hJ⟩, P_132_mp hC⟩
  · rintro ⟨hcomm, ⟨hG, hJ⟩, hC⟩
    let _ : CommRing R := IsMulCommutative.instCommRing
    have hcommU : IsMulCommutative (ULift.{w} R) := isMulCommutative_ulift_iff.mpr hcomm
    let _ : CommRing (ULift.{w} R) := IsMulCommutative.instCommRing
    exact ⟨hcommU, ⟨hG.of_ringEquiv' ULift.ringEquiv.symm, P_134_mpr hJ⟩, P_132_mpr hC⟩

end

end DartLean
