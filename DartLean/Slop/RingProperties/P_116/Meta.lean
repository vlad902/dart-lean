module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_116.Def
public import DartLean.Slop.Products.PiSpectrum
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.PowerSeries.PowerSeriesRegularRing
public import DartLean.Slop.Completion.RegularCompletionIdeal

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_116` (regular ring)

DART records exactly one positive metaproperty for `PROP_000116`: `METAPROP_000012`
(polynomial rings). `METAPROP_000003` (subrings) and `METAPROP_000004` (quotients) are recorded
as false.
-/

/-- **Polynomial rings.** `R` regular `⟹` `R[X]` regular. Classically this is Serre's theorem via
`gl.dim R[X] = gl.dim R + 1` (Matsumura, *Commutative Ring Theory*, Thm. 19.5), but Mathlib already
has it as the instance `Polynomial.isRegularRing_of_isRegularRing`
(`Mathlib.RingTheory.RegularLocalRing.Polynomial`), proved there by the local criterion: the
Noetherian-ness of `R[X]` is the Hilbert basis theorem and the localization of `R[X]` at a prime
`𝔮` is regular because it is a localization of `R_{𝔮 ∩ R}[X]`. So this closes by
instance search. -/
@[dart_metaproperty]
theorem MP_12_P_116 : MP_12 P_116 := by
  dsimp [MP_12, P_116, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hreg⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, inferInstance⟩

/-- **Power series rings — TRUE.**  DART-unrecorded (`METAPROP_000014` has no record for
`PROP_000116`).

`R` regular `⟹` `R⟦X⟧` regular, with no extra hypotheses (`P_116` already carries
`IsNoetherianRing`, which `R⟦X⟧` inherits).  See
`DartLean.PowerSeries.isRegularRing_of_isRegularRing`
(`DartLean/Slop/PowerSeries/PowerSeriesRegularRing.lean`).

This avoids the "flat-local ascent wall": neither flatness of `R → R⟦X⟧` (Chase) nor an identification of
the fibre `κ(𝔭) ⊗_R R⟦X⟧` is needed.  It suffices to check the *maximal* ideals of `R⟦X⟧`
(`isRegularRing_of_localization_maximal_isRegularLocalRing`, `MathlibPRs/PR29802`, whose companion
is Serre's theorem that a regular local ring is a regular ring), and every maximal ideal of `R⟦X⟧`
contains `X`; for such an ideal `M`, `R⟦X⟧_M ⧸ (X)` is the localization of `R` at
`𝔭 = constantCoeff(M)`, and `X` is a nonzerodivisor, so Algebra 10.106.7 / Stacks
[00NU](https://stacks.math.columbia.edu/tag/00NU) lifts regularity from `R_𝔭` to `R⟦X⟧_M`. -/
@[dart_metaproperty]
theorem MP_14_P_116 : MP_14 P_116 := by
  dsimp [MP_14, P_116, RingProperty.left]
  rintro R _ ⟨hcomm, hreg⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsRegularRing R := hreg
  exact ⟨inferInstance, PowerSeries.isRegularRing_of_isRegularRing R⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000116`).

`PROP_000116` ("regular") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_116.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_116 : MP_10 P_116 := MP_10_of_isMulCommutative P_116 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000116`).

`PROP_000116` ("regular") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_116.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_116 : MP_8 P_116 := MP_8_of_isMulCommutative P_116 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000116`).

"A localization of a regular ring is regular" — Matsumura, *Commutative Ring Theory*, Thm. 19.3
(Serre); Stacks [00OE](https://stacks.math.columbia.edu/tag/00OE).

Note the sharp contrast with `P_115` (regular **local**), whose `MP_9` is **refuted**
(`not_MP_9_P_115`): a localization of a regular local ring need not be local (`k⟦x,y⟧[1/x]` has
infinitely many maximal ideals), so it cannot be regular local.  Dropping "local" removes exactly
that obstruction, and what is left is `MP_9`-stable.  `P_115` false / `P_116` true is therefore a
genuinely informative pair for DART, not a redundancy.

Mathlib's `IsRegularRing` is already *defined* pointwise — Noetherian plus
`IsRegularLocalRing (Localization.AtPrime p)` for every prime `p` — so, exactly as for `P_118`
("normal"), the proof needs no regularity theory at all, only prime correspondence:

* Noetherianness of `Localization M` is `IsLocalization.isNoetherianRing` (an instance);
* for a prime `q` of `T := Localization M`, put `p := q.comap (algebraMap R T)`; then
  `IsLocalization.localizationLocalizationAtPrimeIsoLocalization` gives `T_q ≃+* R_p`
  ("a localization of a localization is a localization"), and the hypothesis at `p` transports
  along it by `IsRegularLocalRing.of_ringEquiv` (`P_116/Def.lean`).

`MP_9`'s `Nontrivial (Localization M)` side condition is not used: the zero ring has no primes, so
the pointwise condition is vacuous and `IsNoetherianRing` holds. -/
@[dart_metaproperty]
theorem MP_9_P_116 : MP_9 P_116 := by
  dsimp [MP_9, P_116, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hreg⟩ := h
  have := hreg
  have : IsNoetherianRing R := inferInstance
  refine ⟨inferInstance, isRegularRing_iff.mpr ?_⟩
  intro q hq
  have : IsRegularLocalRing
      (Localization.AtPrime (q.comap (algebraMap R (Localization M)))) :=
    IsRegularRing.isRegularLocalRing_localization _
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M q).toRingEquiv

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000116`).

Free from `MP_9_P_116` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`), and regularity is
stable under localization (Serre; Matsumura Thm. 19.3, Stacks
[00OE](https://stacks.math.columbia.edu/tag/00OE)).

The *quotient* route is unavailable — `k[x] ↠ k[x]/(x²)` is the standard example of a quotient
of a regular ring that is not regular — so this is a case where only the localization
description of a commutative corner suffices.  The bridge's remaining obligation is that `P_116`
holds on the zero ring (`e = 0`): it is Noetherian and has no primes. -/
@[dart_metaproperty]
theorem MP_7_P_116 : MP_7 P_116 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_116 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_116
  intro R _ hs
  have : Subsingleton R := hs
  have hcomm : IsMulCommutative R := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ?_⟩
  have : IsNoetherianRing R := inferInstance
  exact isRegularRing_iff.mpr fun p hp ↦ isEmptyElim (⟨p, hp⟩ : PrimeSpectrum R)

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000116`).

`IsRegularRing` is "Noetherian, and `R_𝔭` is regular local at every prime `𝔭`".  Noetherianity of a
finite product is Mathlib's `Pi` instance; the local half is the `Spec`-decomposition
(`PiSpec.forall_localizationAtPrime`, `DartLean/Slop/Products/PiSpectrum.lean`): every prime of `∏ᵢRᵢ`
misses one coordinate idempotent, and the corresponding projection identifies `(∏ᵢRᵢ)_P` with
`(R j)_𝔭`. -/
@[dart_metaproperty]
theorem MP_5_P_116 : MP_5.{u} P_116 := by
  classical
  dsimp [MP_5, P_116, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  have : ∀ i, IsRegularRing (R i) := h
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  rw [isRegularRing_iff]
  intro P hP
  refine PiSpec.forall_localizationAtPrime (Q := fun A _ => IsRegularLocalRing A) R ?_
    (fun j p hp => (h j).isRegularLocalRing_localization p) P
  intro A B _ _ e hA
  have := hA
  have : IsLocalRing B := e.isLocalRing
  exact IsRegularLocalRing.of_ringEquiv e

/-- **`MP_13` (adic completion) is TRUE for `P_116` (regular).**  DART-unrecorded.  `R̂_I` is
Noetherian and flat over `R`; every maximal `M ⊆ R̂_I` is `𝔪 R̂_I` for a maximal `𝔪 ⊇ I` of `R`,
so the closed fibre of `R_𝔪 → (R̂_I)_M` is a field and the flat local criterion makes `(R̂_I)_M`
regular; Serre's localization theorem (mathlib PR #29802) finishes
(`isRegularRing_adicCompletion`, `DartLean/Slop/Completion/RegularCompletionIdeal.lean`).  No `I ≠ ⊤`
hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_13_P_116 : MP_13 P_116 := by
  intro R _ I _ _ hR
  have := hR.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_116.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hreg⟩ := hR
  exact ⟨⟨⟨mul_comm⟩⟩, isRegularRing_adicCompletion I⟩

end DartLean
