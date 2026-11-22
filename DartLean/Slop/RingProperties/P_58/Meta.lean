module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_58.Def
public import DartLean.Slop.Framework.FieldMetaProperty
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Matrix.CornerZero

@[expose] public section

universe u

namespace DartLean

/-- A proper ideal of a field is `⊥`, so the quotient is isomorphic to the field itself; being an
ordered field transfers along that isomorphism. See `DartLean.MP_4_of_isField`. -/
@[dart_metaproperty]
theorem MP_4_P_58 : MP_4 P_58 := MP_4_of_isField (P := P_58) (fun h ↦ h.1)

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000058`).

`PROP_000058` ("ordered field") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so
`P_58.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_58 : MP_10 P_58 := MP_10_of_isField P_58 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000058`).

`PROP_000058` is formalized here via `SymmetricRingProperty.ofFieldProperty`, so `P_58.left R`
forces `IsField R`.  `MP_9`'s `Nontrivial (Localization S)` hypothesis rules out `0 ∈ S`
(`zero_notMem_of_nontrivial_localization`), so every element of `S` is a nonzero element of a
field, i.e. a unit; `IsLocalization.atUnits` then makes `R` itself a model of the localization and
`Localization S ≃+* R`, along which `well_defined` transports the property back.  In other words
`MP_9` is non-vacuous but degenerate for every field property: the only localizations of a field
that `MP_9` can ask about are the field itself.  See `DartLean.MP_9_of_isField`. -/
@[dart_metaproperty]
theorem MP_9_P_58 : MP_9 P_58 := MP_9_of_isField P_58 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000058`).

`PROP_000058` ("ordered field") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so `P_58.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isField`. -/
@[dart_metaproperty]
theorem MP_8_P_58 : MP_8 P_58 := MP_8_of_isField P_58 fun ⟨h, _⟩ ↦ h

theorem P_58_qWitness : P_58 QWitness.{u} := by
  dsimp [P_58]
  exact ⟨Field.toIsField _, inferInstance, inferInstance⟩

/-- **`MP_13` (adic completion) holds for `P_58`**, DART-unrecorded: a field's only
proper ideal is `⊥`, whose completion is the field itself (`MP_13_of_isField`). -/
@[dart_metaproperty]
theorem MP_13_P_58 : MP_13.{u} P_58 := MP_13_of_isField (P_58 : RingProperty) fun h => h.1

end DartLean
