module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_56.Def
public import DartLean.Slop.Framework.FieldMetaProperty
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Matrix.CornerZero
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.EReal.Inv
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

universe u

namespace DartLean

/-- A proper ideal of a field is `⊥`, so the quotient is isomorphic to the field itself; the
Euclidean condition transfers along that isomorphism. See `DartLean.MP_4_of_isField`. -/
@[dart_metaproperty]
theorem MP_4_P_56 : MP_4 P_56 := MP_4_of_isField (P := P_56) (fun h ↦ h.1)

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000056`).

`PROP_000056` ("Euclidean field") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so
`P_56.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_56 : MP_10 P_56 := MP_10_of_isField P_56 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000056`).

`PROP_000056` is formalized here via `SymmetricRingProperty.ofFieldProperty`, so `P_56.left R`
forces `IsField R`.  `MP_9`'s `Nontrivial (Localization S)` hypothesis rules out `0 ∈ S`
(`zero_notMem_of_nontrivial_localization`), so every element of `S` is a nonzero element of a
field, i.e. a unit; `IsLocalization.atUnits` then makes `R` itself a model of the localization and
`Localization S ≃+* R`, along which `well_defined` transports the property back.  In other words
`MP_9` is non-vacuous but degenerate for every field property: the only localizations of a field
that `MP_9` can ask about are the field itself.  See `DartLean.MP_9_of_isField`. -/
@[dart_metaproperty]
theorem MP_9_P_56 : MP_9 P_56 := MP_9_of_isField P_56 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000056`).

`PROP_000056` ("Euclidean field") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofFieldProperty`: `ofFieldProperty` existentially quantifies an `IsField R` witness inside `toPred`, so `P_56.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isField`. -/
@[dart_metaproperty]
theorem MP_8_P_56 : MP_8 P_56 := MP_8_of_isField P_56 fun ⟨h, _⟩ ↦ h

/-- The reals, in `Type u`: a Euclidean field. -/
abbrev RWitness : Type u := ULift.{u} ℝ

theorem P_56_rWitness : P_56 RWitness.{u} := by
  dsimp [P_56]
  refine ⟨Field.toIsField _, inferInstance, inferInstance, fun x hx => ?_⟩
  refine ⟨ULift.up (Real.sqrt x.down), ?_⟩
  have hx' : (0 : ℝ) ≤ x.down := hx
  exact ULift.ext (Real.mul_self_sqrt hx').symm

/-- **`MP_13` (adic completion) holds for `P_56`**, DART-unrecorded: a field's only
proper ideal is `⊥`, whose completion is the field itself (`MP_13_of_isField`). -/
@[dart_metaproperty]
theorem MP_13_P_56 : MP_13.{u} P_56 := MP_13_of_isField (P_56 : RingProperty) fun h => h.1

end DartLean
