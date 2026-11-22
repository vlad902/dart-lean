module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_59.Def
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

/-- A proper ideal of a field is `⊥`, so the quotient is isomorphic to the field itself; the
Pythagorean condition transfers along that isomorphism. See `DartLean.MP_4_of_isField`. -/
@[dart_metaproperty]
theorem MP_4_P_59 : MP_4 P_59 := MP_4_of_isField (P := P_59) (fun h ↦ h.1)

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000059`).

`PROP_000059` ("Pythagorean field") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so
`P_59.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_59 : MP_10 P_59 := MP_10_of_isField P_59 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000059`).

`PROP_000059` is formalized here via `SymmetricRingProperty.ofFieldProperty`, so `P_59.left R`
forces `IsField R`.  `MP_9`'s `Nontrivial (Localization S)` hypothesis rules out `0 ∈ S`
(`zero_notMem_of_nontrivial_localization`), so every element of `S` is a nonzero element of a
field, i.e. a unit; `IsLocalization.atUnits` then makes `R` itself a model of the localization and
`Localization S ≃+* R`, along which `well_defined` transports the property back.  In other words
`MP_9` is non-vacuous but degenerate for every field property: the only localizations of a field
that `MP_9` can ask about are the field itself.  See `DartLean.MP_9_of_isField`. -/
@[dart_metaproperty]
theorem MP_9_P_59 : MP_9 P_59 := MP_9_of_isField P_59 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000059`).

`PROP_000059` ("Pythagorean field") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so `P_59.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isField`. -/
@[dart_metaproperty]
theorem MP_8_P_59 : MP_8 P_59 := MP_8_of_isField P_59 fun ⟨h, _⟩ ↦ h

/-- An algebraically closed field is Pythagorean: `x² + y²` is itself a square. -/
abbrev ACWitness₅₉ : Type u := AlgebraicClosure (ULift.{u} ℚ)

theorem P_59_acWitness : P_59 ACWitness₅₉.{u} := by
  dsimp [P_59]
  refine ⟨Field.toIsField _, fun x y => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (k := ACWitness₅₉.{u}) (x * x + y * y)
    (n := 2) (by norm_num)
  exact ⟨z, by rw [← hz]; ring⟩

/-- **`MP_13` (adic completion) holds for `P_59`**, DART-unrecorded: a field's only
proper ideal is `⊥`, whose completion is the field itself (`MP_13_of_isField`). -/
@[dart_metaproperty]
theorem MP_13_P_59 : MP_13.{u} P_59 := MP_13_of_isField (P_59 : RingProperty) fun h => h.1

end DartLean
