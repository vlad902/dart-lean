module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_57.Def
public import DartLean.Slop.Framework.FieldMetaProperty
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import DartLean.Slop.Completion.AdicCompletionEngines
public import Mathlib.Algebra.Field.ULift

@[expose] public section

universe u

namespace DartLean

/-- A proper ideal of a field is `⊥`, so the quotient is isomorphic to the field itself; quadratic
closedness transfers along that isomorphism. See `DartLean.MP_4_of_isField`. -/
@[dart_metaproperty]
theorem MP_4_P_57 : MP_4 P_57 := MP_4_of_isField (P := P_57) (fun h ↦ h.1)

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000057`).

`PROP_000057` ("quadratically closed field") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so
`P_57.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_57 : MP_10 P_57 := MP_10_of_isField P_57 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000057`).

`PROP_000057` is formalized here via `SymmetricRingProperty.ofFieldProperty`, so `P_57.left R`
forces `IsField R`.  `MP_9`'s `Nontrivial (Localization S)` hypothesis rules out `0 ∈ S`
(`zero_notMem_of_nontrivial_localization`), so every element of `S` is a nonzero element of a
field, i.e. a unit; `IsLocalization.atUnits` then makes `R` itself a model of the localization and
`Localization S ≃+* R`, along which `well_defined` transports the property back.  In other words
`MP_9` is non-vacuous but degenerate for every field property: the only localizations of a field
that `MP_9` can ask about are the field itself.  See `DartLean.MP_9_of_isField`. -/
@[dart_metaproperty]
theorem MP_9_P_57 : MP_9 P_57 := MP_9_of_isField P_57 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000057`).

`PROP_000057` ("quadratically closed field") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so `P_57.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isField`. -/
@[dart_metaproperty]
theorem MP_8_P_57 : MP_8 P_57 := MP_8_of_isField P_57 fun ⟨h, _⟩ ↦ h

/-- An algebraically closed field in `Type u`; every element of it is a square. -/
abbrev ACWitness₅₇ : Type u := AlgebraicClosure (ULift.{u} ℚ)

theorem ACWitness₅₇.exists_sq (x : ACWitness₅₇.{u}) : ∃ y : ACWitness₅₇.{u}, x = y * y := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (k := ACWitness₅₇.{u}) x (n := 2) (by norm_num)
  exact ⟨y, by rw [← hy]; ring⟩

theorem P_57_acWitness : P_57 ACWitness₅₇.{u} := by
  dsimp [P_57]
  exact ⟨Field.toIsField _, ACWitness₅₇.exists_sq⟩

/-- **`MP_13` (adic completion) holds for `P_57`**, DART-unrecorded: a field's only
proper ideal is `⊥`, whose completion is the field itself (`MP_13_of_isField`). -/
@[dart_metaproperty]
theorem MP_13_P_57 : MP_13.{u} P_57 := MP_13_of_isField (P_57 : RingProperty) fun h => h.1

end DartLean
