module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_112.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.ZeroRingWitness
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_112` ("Prufer domain")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000112`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000112`).

`PROP_000112` ("Prufer domain") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_112.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_112 : MP_10 P_112 := MP_10_of_isMulCommutative P_112 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000112`).

`PROP_000112` ("Prufer domain") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_112.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_112 : MP_8 P_112 := MP_8_of_isMulCommutative P_112 fun ⟨h, _⟩ ↦ h

theorem P_112_qWitness : P_112 QWitness.{u} := by dsimp [P_112]; exact ⟨inferInstance, inferInstance, fun I _ => inferInstance⟩

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000112`).

"A localization of a Prüfer domain is a Prüfer domain" — Gilmer, *Multiplicative Ideal Theory*,
Thm. 22.1; Fuchs–Salce, *Modules over Non-Noetherian Domains*, Ch. III; Larsen–McCarthy,
*Multiplicative Theory of Ideals*, Ch. VI.

With DART's definition ("a domain whose finitely generated ideals are projective") the proof is two
steps, and the first is the one that has to be done by hand because it is *not* the general
"every ideal is extended" fact:

1. **Descent of the ideal.**  A finitely generated ideal `J` of `T := S⁻¹R` is `f_* I` for some
   *finitely generated* `I ⊆ R` (`exists_fg_ideal_map_eq`,
   `DartLean/Slop/Framework/LocalizationMetaProperty.lean`, proved by clearing denominators — note the
   contraction `J ∩ R` itself is generally **not** finitely generated, so
   `IsLocalization.map_comap` does not suffice).
2. **Ascent of projectivity.**  `Module.Projective R I` holds by hypothesis, and projectivity is
   preserved by base change along `R → T`: Mathlib's `Module.projective_of_isLocalizedModule`
   applied to `Submodule.toLocalized'` gives `Module.Projective T (I.localized' T S _)`, and
   `Submodule.localized'_eq_span` identifies that submodule with `span T (f '' I) = f_* I = J`.

The domain conjunct is `IsLocalization.isDomain_of_le_nonZeroDivisors`, whose `S ≤ R⁰` hypothesis
`MP_9`'s `Nontrivial (Localization S)` supplies
(`le_nonZeroDivisors_of_nontrivial_localization`); as for `P_68`/`P_111`/`P_127` that side
condition is genuinely used, since `0 ∈ S` gives the zero ring, which is not a domain.

Companion finding: the same two steps with "projective" replaced by "principal" give
`IsBezout.of_localization` (`P_67/Meta.lean`), i.e. `MP_9_P_67`/`MP_9_P_68`. -/
@[dart_metaproperty]
theorem MP_9_P_112 : MP_9 P_112 := by
  dsimp [MP_9, P_112, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hdom, hproj⟩ := h
  have := hdom
  have hle : S ≤ nonZeroDivisors R := le_nonZeroDivisors_of_nontrivial_localization S
  have hdomT : IsDomain (Localization S) := IsLocalization.isDomain_of_le_nonZeroDivisors _ hle
  refine ⟨inferInstance, hdomT, ?_⟩
  intro J hJ
  obtain ⟨I, hIfg, rfl⟩ := exists_fg_ideal_map_eq S hJ
  have hIproj : Module.Projective R I := hproj I hIfg
  have hloc : Module.Projective (Localization S)
      (I.localized' (Localization S) S (Algebra.linearMap R (Localization S))) :=
    Module.projective_of_isLocalizedModule S
      (I.toLocalized' (Localization S) S (Algebra.linearMap R (Localization S)))
  have heq : I.localized' (Localization S) S (Algebra.linearMap R (Localization S)) =
      Ideal.map (algebraMap R (Localization S)) I := by
    rw [Submodule.localized'_eq_span]
    rfl
  exact heq ▸ hloc

end DartLean
