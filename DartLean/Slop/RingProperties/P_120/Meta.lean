module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_120.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Completion.AdicCompletionPowerSeries
public import DartLean.Slop.RingProperties.P_10.Meta
public import DartLean.Slop.PowerSeries.PowerSeriesPrincipal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_120` ("analytically unramified")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000120`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000120`).

`PROP_000120` ("analytically unramified") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_120.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_120 : MP_10 P_120 := MP_10_of_isMulCommutative P_120 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000120`).

`PROP_000120` ("analytically unramified") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_120.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_120 : MP_8 P_120 := MP_8_of_isMulCommutative P_120 fun ⟨h, _⟩ ↦ h

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_120` -/

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000120`).  `MP_14 P_120` is **true**.

Contrast DART's own `METAPROP_000012` (polynomial rings), recorded **false** for `PROP_000120` —
and trivially so, since `R[X]` is never local (`X` and `1 - X` are both nonunits).  Power series
behave in the opposite way: `R⟦X⟧` *is* local whenever `R` is
(`isLocalRing_powerSeries`), and its completion is exactly the power series ring over the
completion of `R`.

Two ingredients:

* `AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv`
  (`DartLean/Slop/Completion/AdicCompletionPowerSeries.lean`):
  `AdicCompletion 𝔫 R⟦X⟧ ≃+* (AdicCompletion 𝔪 R)⟦X⟧` for `𝔫 = maximalIdeal R⟦X⟧`, valid for
  **every** local ring — no Noetherian or finitely-generated-`𝔪` hypothesis, which matters here
  because `P_120` is formalized without one (see `P_120/Def.lean`).
* `isReduced_powerSeries` (`P_10/Meta.lean`): reducedness passes to power series rings.

So `R̂` reduced ⟹ `R̂⟦X⟧` reduced ⟹ (transport along the isomorphism) the completion of `R⟦X⟧` is
reduced. -/
@[dart_metaproperty]
theorem MP_14_P_120 : MP_14 P_120 := by
  dsimp [MP_14, P_120, RingProperty.left]
  rintro R _ ⟨hcomm, hloc, hred⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsLocalRing R := hloc
  have _ : IsReduced (AdicCompletion (IsLocalRing.maximalIdeal R) R) := hred
  have hlocPS : IsLocalRing (PowerSeries R) := isLocalRing_powerSeries R
  refine ⟨inferInstance, hlocPS, ?_⟩
  have hRed : IsReduced (PowerSeries (AdicCompletion (IsLocalRing.maximalIdeal R) R)) :=
    isReduced_powerSeries _
  have hn : AdicCompletionPowerSeries.nId R = IsLocalRing.maximalIdeal (PowerSeries R) :=
    AdicCompletionPowerSeries.nId_eq_maximalIdeal
  rw [← hn]
  exact isReduced_of_injective
    (AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv R).toRingHom
    (AdicCompletionPowerSeries.adicCompletionPowerSeriesEquiv R).injective

end DartLean
