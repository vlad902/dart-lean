module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_111.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import Mathlib.RingTheory.DedekindDomain.Dvr

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_111` ("Dedekind domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000111`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000111`).

"A localization of a Dedekind domain is a Dedekind domain" — classical (e.g. Bourbaki,
*Commutative Algebra*, Ch. VII §2; Matsumura, *Commutative Ring Theory*, §11), and available in
Mathlib as `IsLocalization.isDedekindDomain`.

Two points make the statement **uniformly true** rather than needing a side condition:

* The hypothesis `IsLocalization.isDedekindDomain` needs is `M ≤ A⁰`, i.e. the submonoid consists
  of nonzerodivisors.  `MP_9`'s standing `Nontrivial (Localization S)` hypothesis supplies exactly
  this (`le_nonZeroDivisors_of_nontrivial_localization`, `DartLean/Slop/Framework/LocalizationMetaProperty.lean`):
  in a domain every nonzero element is a nonzerodivisor, and a nontrivial localization forces
  `0 ∉ S`.  Without `Nontrivial (Localization S)` the statement is false only in the degenerate way
  (`0 ∈ S` gives the zero ring, which is not a domain).
* The classical statement is often phrased "…is Dedekind **or a field**" — e.g. `S = R \ {0}`
  localizes a Dedekind domain to its fraction field.  Mathlib's `IsDedekindDomain` is *satisfied by
  fields* (`Ring.DimensionLEOne` is vacuous when the only prime is `⊥`, and a field is Noetherian,
  a domain, and integrally closed), so no case split is needed here and `MP_9 P_111` is true on the
  nose.  Likewise `PROP_000111` is implied by `PROP_000054`, "field", in DART's rule base. -/
@[dart_metaproperty]
theorem MP_9_P_111 : MP_9 P_111 := by
  dsimp [MP_9, P_111, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hdd⟩ := h
  have := hdd
  have hle : M ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization M
  have : IsDomain (Localization M) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  exact ⟨inferInstance, IsLocalization.isDedekindDomain R hle (Localization M)⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000111`).

`PROP_000111` ("Dedekind domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_111.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_111 : MP_10 P_111 := MP_10_of_isMulCommutative P_111 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000111`).

`PROP_000111` ("Dedekind domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_111.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_111 : MP_8 P_111 := MP_8_of_isMulCommutative P_111 fun ⟨h, _⟩ ↦ h

theorem P_111_qWitness : P_111 QWitness.{u} := by dsimp [P_111]; exact ⟨inferInstance, inferInstance⟩

end DartLean
