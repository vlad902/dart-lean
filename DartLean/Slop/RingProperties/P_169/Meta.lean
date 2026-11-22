module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_169.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_169` ("almost maximal domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000169`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000169`).

`PROP_000169` ("almost maximal domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_169.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_169 : MP_10 P_169 := MP_10_of_isMulCommutative P_169 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000169`).

`PROP_000169` ("almost maximal domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_169.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_169 : MP_8 P_169 := MP_8_of_isMulCommutative P_169 fun ⟨h, _⟩ ↦ h

theorem P_169_qWitness : P_169 QWitness.{u} := by
  refine ⟨inferInstance, inferInstance, inferInstance, fun I hI => ?_⟩
  have htop : I = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top I).resolve_left hI
  subst htop
  have : Subsingleton (QWitness.{u} ⧸ (⊤ : Ideal QWitness.{u})) := inferInstance
  refine ⟨inferInstance, fun ι J c _ => ⟨0, fun i => ?_⟩⟩
  rw [Subsingleton.elim ((0 : QWitness.{u} ⧸ (⊤ : Ideal QWitness.{u})) - c i) 0]
  exact (J i).zero_mem

end DartLean
