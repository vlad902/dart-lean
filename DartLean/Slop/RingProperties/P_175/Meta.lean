module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_175` ("?-ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000175`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000175`).

`PROP_000175` ("?-ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_175.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_175 : MP_10 P_175 := MP_10_of_isMulCommutative P_175 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000175`).

`PROP_000175` ("?-ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_175.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_175 : MP_8 P_175 := MP_8_of_isMulCommutative P_175 fun ⟨h, _⟩ ↦ h

/-- **`MP_11` ("is local") is TRUE for `P_175` (?-ring), vacuously.** DaRT-unrecorded. A ?-ring is
by definition not local, but every localization at a prime is local, so for a nontrivial `R` the
hypothesis "every `R_𝔭` is a ?-ring" already fails at any maximal ideal. -/
@[dart_metaproperty]
theorem MP_11_P_175 : MP_11 P_175 := by
  intro R _ _ H
  obtain ⟨M, hM⟩ := Ideal.exists_maximal R
  obtain ⟨_, _, _, hnl⟩ := @H M hM.isPrime
  exact absurd (inferInstance : IsLocalRing (Localization.AtPrime M)) hnl

end DartLean
