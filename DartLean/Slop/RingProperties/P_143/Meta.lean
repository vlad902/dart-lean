module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_143.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Excellence.GeomRegularFibre
public import DartLean.Slop.Framework.QuotientCorrespondence
public import DartLean.Slop.RingProperties.P_34.Def
public import DartLean.Slop.Completion.MvPowerSeriesComplete

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_143` ("complete local")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000143`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000143`).

`PROP_000143` ("complete local") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_143.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_143 : MP_10 P_143 := MP_10_of_isMulCommutative P_143 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000143`).

`PROP_000143` ("complete local") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_143.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_143 : MP_8 P_143 := MP_8_of_isMulCommutative P_143 fun ⟨h, _⟩ ↦ h

/-! ### Quotients (`MP_4`) — **FALSE as stated; true under a Noetherian reading** -/

/-- **Quotients of a *Noetherian* complete local ring are complete local.**

This is the `MP_4` statement for `P_143` with the extra hypothesis `IsNoetherianRing R`, which is
exactly the hypothesis the general statement is missing (see `not_MP_4_P_143`): a quotient of
a local ring by a proper ideal is local, precompleteness always descends along a surjection, and
Hausdorffness of `R ⧸ I` — i.e. closedness of `I` in the `𝔪`-adic topology — is Krull's
intersection theorem, which needs Noetherianness.  The completeness content is
`DartLean.isAdicComplete_quotient` (`DartLean/Slop/Excellence/GeomRegularFibre.lean`); `I ≠ ⊤` is used, and
needed, to keep the quotient nontrivial (`IsLocalRing` forces `Nontrivial`).

Classically: Matsumura, *Commutative Ring Theory*, Theorem 8.1/8.7 (`R` complete Noetherian local
⟹ `R ⧸ I` complete Noetherian local); Stacks [0316](https://stacks.math.columbia.edu/tag/0316). -/
theorem P_143_quotient_of_isNoetherianRing {R : Type u} [Ring R] [IsNoetherianRing R]
    (I : TwoSidedIdeal R) (hI : I ≠ ⊤) (h : P_143.left R) : P_143.left I.ringCon.Quotient := by
  obtain ⟨hcomm, hloc, hcomplete⟩ := h
  let : CommRing R := IsMulCommutative.instCommRing
  have : IsLocalRing R := hloc
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomplete
  have hne : I.asIdeal ≠ ⊤ := (asIdeal_ne_top_iff I).2 hI
  have : Nontrivial (R ⧸ I.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr hne
  have hlocQ : IsLocalRing (R ⧸ I.asIdeal) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I.asIdeal) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (IsLocalRing.maximalIdeal (R ⧸ I.asIdeal)) (R ⧸ I.asIdeal) :=
    isAdicComplete_quotient I.asIdeal
  exact (P_143 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, hlocQ, inferInstance⟩

/-! ### `MP_5`/`MP_6` (products) are **FALSE** for `P_143` -/

/-- **Power series rings.**  DART-unrecorded (`METAPROP_000014` has no record for `PROP_000143`).

`R⟦X⟧` is complete local whenever `R` is.  Locality is Mathlib's
`MvPowerSeries.instIsLocalRing` (a power series is a unit iff its constant coefficient is), and
completeness is `isAdicComplete_maximalIdeal_powerSeries`
(`DartLean/Slop/Completion/MvPowerSeriesComplete.lean`), which was built for the `MP_13` column: the powers
of `maximalIdeal R⟦X⟧` are exactly the coefficient filtration
`f ∈ 𝔐 ^ k ↔ ∀ j, coeff j f ∈ 𝔪 ^ (k - j)`, so Hausdorffness and precompleteness are both read off
coefficientwise from those of `R`.

**No Noetherian hypothesis is needed** — matching `P_143`'s own predicate, which (following DART)
has none.  Classically this is the statement that `R⟦X₁,…,X_n⟧` is a complete local ring over a
complete local `R` (Matsumura, *Commutative Ring Theory*, §8 Exercise 8.6 / Nagata, *Local Rings*
(1962) §17), usually stated only for Noetherian `R`.

Sharp contrast with `METAPROP_000012`, which DART records **false**: `R[X]` is never local at all,
let alone complete. -/
@[dart_metaproperty]
theorem MP_14_P_143 : MP_14 P_143 := by
  dsimp [MP_14, P_143, RingProperty.left]
  rintro R _ ⟨hcomm, hloc, hcomplete⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsLocalRing R := hloc
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal R) R := hcomplete
  exact ⟨inferInstance, inferInstance, isAdicComplete_maximalIdeal_powerSeries R⟩

end DartLean
