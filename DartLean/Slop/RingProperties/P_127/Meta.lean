module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_127.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_127` ("normal domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000127`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000127`).

"A localization of an integrally closed domain is integrally closed" — classical (Bourbaki,
*Commutative Algebra*, Ch. V §1 no. 5, Prop. 16; Matsumura, *Commutative Ring Theory*, Cor. to
Thm 9.2; Stacks [00GY]).  Both halves of `P_127`'s predicate (`IsDomain R ∧ IsIntegrallyClosed R`)
are already in Mathlib for localizations:

* `IsLocalization.isDomain_of_le_nonZeroDivisors` gives `IsDomain (Localization S)`;
* `isIntegrallyClosed_of_isLocalization` gives `IsIntegrallyClosed (Localization S)`.

Both want the hypothesis `S ≤ R⁰`, which `MP_9`'s standing `Nontrivial (Localization S)` supplies:
it forces `0 ∉ S`, and in a domain every nonzero element is a nonzerodivisor
(`le_nonZeroDivisors_of_nontrivial_localization`, `DartLean/Slop/Framework/LocalizationMetaProperty.lean`).
Note the localization here is taken at an arbitrary submonoid, not just at a prime; the fraction
field of `R` serves as the fraction field of `Localization S` too, which is why "integrally closed
in its own fraction field" transports. -/
@[dart_metaproperty]
theorem MP_9_P_127 : MP_9 P_127 := by
  dsimp [MP_9, P_127, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hdom, hic⟩ := h
  have := hdom
  have := hic
  have hle : M ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization M
  have : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  exact ⟨inferInstance, inferInstance,
    isIntegrallyClosed_of_isLocalization (Localization M) M hle⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000127`).

`PROP_000127` ("normal domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_127.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_127 : MP_10 P_127 := MP_10_of_isMulCommutative P_127 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000127`).

`PROP_000127` ("normal domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_127.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_127 : MP_8 P_127 := MP_8_of_isMulCommutative P_127 fun ⟨h, _⟩ ↦ h

theorem P_127_qWitness : P_127 QWitness.{u} := by dsimp [P_127]; exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000127`).

"`R` an integrally closed domain `⟹` `R[X]` an integrally closed domain" — classical (Bourbaki,
*Commutative Algebra*, Ch. V §1 no. 3; Cohn, *Bezout rings and their subrings*, §2); Stacks
[030A](https://stacks.math.columbia.edu/tag/030A).  Both conjuncts are Mathlib instances:
`Polynomial.instIsDomain` and the `@[stacks 030A]` instance
`[IsDomain R] [IsIntegrallyClosed R] → IsIntegrallyClosed R[X]` in
`Mathlib/RingTheory/Polynomial/IsIntegral.lean`.  (This is the same pair of instances already used
by `MP_12_P_126` for the Schreier-domain property.) -/
@[dart_metaproperty]
theorem MP_12_P_127 : MP_12 P_127 := by
  dsimp [MP_12, P_127, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hdom, hic⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsDomain R := hdom
  have _ : IsIntegrallyClosed R := hic
  exact ⟨inferInstance, inferInstance, inferInstance⟩

end DartLean
