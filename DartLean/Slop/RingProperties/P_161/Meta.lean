module

public import DartLean.Slop.RingProperties.P_161.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Products.PiDomainFamilyProducts
public import DartLean.Slop.Framework.LocalStalkEngines
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.RingTheory.Henselian
public import MathlibPRs.PR28683.RingTheory.RegularLocalRing.Basic

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_161` ("complete discrete valuation ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000161`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000161`).

`PROP_000161` ("complete discrete valuation ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_161.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_161 : MP_10 P_161 := MP_10_of_isMulCommutative P_161 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000161`).

`PROP_000161` ("complete discrete valuation ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_161.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_161 : MP_8 P_161 := MP_8_of_isMulCommutative P_161 fun ⟨h, _⟩ ↦ h

/-! ### Products (`MP_5`/`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000161`). -/

/-- **A complete discrete valuation ring in `Type u`**: `(ULift ℚ)⟦X⟧`.

Mathlib supplies `IsDiscreteValuationRing k⟦X⟧` for a field `k` and
`IsAdicComplete (Ideal.span {X}) k⟦X⟧`; `PowerSeries.maximalIdeal_eq_span_X` identifies the two
ideals, and this is packaged as an instance in `DartLean/Slop/Products/PiDomainFamilyProducts.lean`.
Unlike `ℤ_[p]`, no universe lifting of instances is needed: `PowerSeries R : Type u` whenever
`R : Type u`.  (The witness costs only four `inferInstance`s.) -/
theorem P_161_qPowerSeries : P_161.left PiDomainObstruction.QPowerSeries.{u} :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- **`MP_11` ("is local") is TRUE for `P_161` (complete DVR), vacuously.** DaRT-unrecorded. As for
`P_160`: the stalk at a minimal prime is a field, never a DVR (`MP_11_of_not_isField`). -/
@[dart_metaproperty]
theorem MP_11_P_161 : MP_11 P_161 :=
  MP_11_of_not_isField fun {K} _ h => by
    obtain ⟨_, hdom, _, _⟩ := h
    exact ⟨hdom, IsDiscreteValuationRing.not_isField K⟩

/-- **`MP_13` (adic completion) is TRUE for `P_161` (complete DVR).**  DaRT-unrecorded.  A proper
ideal of a DVR is `⊥` or `𝔪ᵏ` with `k ≥ 1`; a complete DVR is adically complete for both
(`IsAdicComplete.bot`, `isAdicComplete_pow`), so `R ≅ R̂` (`AdicCompletion.ofAlgEquiv`). -/
@[dart_metaproperty]
theorem MP_13_P_161 : MP_13 P_161 := by
  intro R _ I _ hI hP
  have := hP.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_161.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  have hP' := hP
  obtain ⟨_, hdom, hdvr, hcomp⟩ := hP'
  have hIc : IsAdicComplete I R := by
    rcases eq_or_ne I ⊥ with rfl | hbot
    · infer_instance
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, rfl⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hbot hϖ
    have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd (by simp) hI
      · exact h
    rw [← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    exact isAdicComplete_pow hn
  exact P_161.well_defined (AdicCompletion.ofAlgEquiv I).toRingEquiv hP

end DartLean
