module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import MathlibPRs.PR35561.RingTheory.RegularLocalRing.PowerSeries
public import DartLean.Slop.Completion.RegularCompletionIdeal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_115` ("regular local")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000115`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000115`).

`PROP_000115` ("regular local") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_115.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_115 : MP_10 P_115 := MP_10_of_isMulCommutative P_115 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000115`).

`PROP_000115` ("regular local") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_115.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_115 : MP_8 P_115 := MP_8_of_isMulCommutative P_115 fun ⟨h, _⟩ ↦ h

/-! ## Power series rings (`MP_14`) — **TRUE** -/

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000115`).
`R⟦X⟧` is regular local whenever `R` is (`PowerSeries.isRegularLocalRing_of_isRegularLocalRing`,
mathlib PR #35561; Matsumura, *Commutative Ring Theory*, Thm. 19.5).

Sharp contrast with `METAPROP_000012`, which DART records **false** for `PROP_000115`: `R[X]` is
never local. -/
@[dart_metaproperty]
theorem MP_14_P_115 : MP_14 P_115 := by
  dsimp [MP_14, P_115, RingProperty.left]
  rintro R _ ⟨hcomm, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsRegularLocalRing R := hreg
  exact ⟨inferInstance, PowerSeries.isRegularLocalRing_of_isRegularLocalRing⟩

/-- **`MP_13` (adic completion) is TRUE for `P_115` (regular local).**  DART-unrecorded.  For a
regular local `R` and any proper `I`, `R̂_I` is Noetherian, local and flat over `R` with closed
fibre the residue field, so it is regular by the flat local criterion
(`isRegularLocalRing_adicCompletion_of_ne_top`, `DartLean/Slop/Completion/RegularCompletionIdeal.lean`). -/
@[dart_metaproperty]
theorem MP_13_P_115 : MP_13 P_115 := by
  intro R _ I _ hI hR
  have := hR.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_115.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hreg⟩ := hR
  exact ⟨⟨⟨mul_comm⟩⟩, isRegularLocalRing_adicCompletion_of_ne_top I hI⟩

end DartLean
