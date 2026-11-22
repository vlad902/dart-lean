module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_117.Def
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.PowerSeries.PowerSeriesCohenMacaulay
public import DartLean.Slop.CommutativeAlgebra.CohenMacaulayCompletionIdeal
public import MathlibPRs.PR28599.RingTheory.CohenMacaulay.Polynomial

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_117` ("Cohen-Macaulay")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000117`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000117`).

`PROP_000117` ("Cohen-Macaulay") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_117.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_117 : MP_10 P_117 := MP_10_of_isMulCommutative P_117 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000117`).

`PROP_000117` ("Cohen-Macaulay") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_117.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_117 : MP_8 P_117 := MP_8_of_isMulCommutative P_117 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000117`), proved here as the prerequisite for `MP_7_P_117` below.

"A localization of a Cohen–Macaulay ring is Cohen–Macaulay" — Bruns–Herzog,
*Cohen–Macaulay Rings*, CUP Studies in Adv. Math. **39**, Thm. 2.1.3(b)/§2.1; Matsumura,
*Commutative Ring Theory*, Thm. 17.5; Stacks [00NB](https://stacks.math.columbia.edu/tag/00NB).

Exactly the mechanical pattern already used for `P_116` (regular), `P_118` (normal) and `P_121`
(Gorenstein): PR #26218 states `IsCohenMacaulayRing R ↔ ∀ p prime,
IsCohenMacaulayLocalRing (Localization.AtPrime p)` (`isCohenMacaulayRing_def`), so no depth
theory is needed, only prime correspondence — for a prime `q` of `T := Localization M`, put
`p := q.comap (algebraMap R T)`; then `IsLocalization.localizationLocalizationAtPrimeIsoLocalization`
gives `R_p ≃+* T_q`, and the hypothesis at `p` transports along it.  DART's extra Noetherian
conjunct is `IsLocalization.isNoetherianRing`.

`MP_9`'s `Nontrivial (Localization M)` side condition is not used: the zero ring has no primes. -/
@[dart_metaproperty]
theorem MP_9_P_117 : MP_9 P_117 := by
  dsimp [MP_9, P_117, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hnoeth, hCM⟩ := h
  have hnoethT : IsNoetherianRing (Localization M) :=
    IsLocalization.isNoetherianRing M (Localization M) hnoeth
  refine ⟨inferInstance, hnoethT, (isCohenMacaulayRing_def _).mpr ?_⟩
  intro q hq
  have : IsCohenMacaulayLocalRing
      (Localization.AtPrime (q.comap (algebraMap R (Localization M)))) :=
    (isCohenMacaulayRing_def R).mp hCM _ inferInstance
  exact isCohenMacaulayLocalRing_of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M q).toRingEquiv

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000117`).

Free from `MP_9_P_117` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`).

The *quotient* route is unavailable — `k[x,y] ↠ k[x,y]/(x², xy)` is a quotient of a
Cohen–Macaulay ring that is not Cohen–Macaulay — so only the localization description of a
commutative corner applies.  Remaining obligation: `P_117` holds on the zero ring (`e = 0`),
which is Noetherian and has no primes at all. -/
@[dart_metaproperty]
theorem MP_7_P_117 : MP_7 P_117 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_117 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_117
  intro R _ hs
  have : Subsingleton R := hs
  have hcomm : IsMulCommutative R := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, inferInstance, ?_⟩
  exact (isCohenMacaulayRing_def R).mpr fun p hp ↦ isEmptyElim (⟨p, hp⟩ : PrimeSpectrum R)

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000117`).

Both conjuncts survive a finite product.  Noetherianity is Mathlib's `Pi` instance; the
Cohen–Macaulay conjunct is stalk-local by construction, and every prime `P` of `∏ᵢRᵢ` misses one
coordinate idempotent, so `(∏ᵢRᵢ)_P ≃+* (R j)_𝔭` for a prime `𝔭` of a single factor
(`PiSpec.forall_localizationAtPrime`, `DartLean/Slop/Products/PiSpectrum.lean`).  Noetherianity of the
factor's localization is carried alongside because `isCohenMacaulayLocalRing_of_ringEquiv`
requires it on the source. -/
@[dart_metaproperty]
theorem MP_5_P_117 : MP_5.{u} P_117 := by
  classical
  dsimp [MP_5, P_117, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  have : ∀ i, IsNoetherianRing (R i) := fun i => (h i).1
  refine ⟨PiSpec.isMulCommutative_pi hcomm, inferInstance, ?_⟩
  refine (isCohenMacaulayRing_def _).mpr fun P hP => ?_
  have := hP
  refine (PiSpec.forall_localizationAtPrime
    (Q := fun A _ => IsNoetherianRing A ∧ IsCohenMacaulayLocalRing A) R ?_ ?_ P).2
  · rintro A B _ _ e ⟨hn, hcm⟩
    have := hn
    have := hcm
    exact ⟨isNoetherianRing_of_ringEquiv A e, isCohenMacaulayLocalRing_of_ringEquiv e⟩
  · intro j p hp
    exact ⟨IsLocalization.isNoetherianRing p.primeCompl _ (h j).1, (h j).2.CM_localize p hp⟩

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000117`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000117` ("Cohen-Macaulay") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_117.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence Cohen-Macaulay), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000117`).

"If `R` is a Noetherian Cohen–Macaulay ring then `R[X]` is Cohen–Macaulay" — Matsumura,
*Commutative Ring Theory*, Thm. 17.7; Bruns–Herzog, *Cohen–Macaulay Rings*, Thm. 2.1.9; Stacks
[00ND](https://stacks.math.columbia.edu/tag/00ND) ("Suppose `R` is a Noetherian Cohen-Macaulay
ring.  Any polynomial algebra over `R` is Cohen-Macaulay").

Both conjuncts of `P_117` hold: `IsNoetherianRing R[X]` is the Hilbert
basis theorem (Mathlib instance), and `IsCohenMacaulayRing R[X]` is `Polynomial.isCM_of_isCM`
(mathlib PR #28599, `MathlibPRs/PR28599/RingTheory/CohenMacaulay/Polynomial.lean`), whose proof is
the standard localization argument: for a prime `𝔮` of `R[X]` with `q := 𝔮 ∩ R`, the ring
`(R[X])_𝔮` is a localization of `(R_q)[X]`, and CM-ness of the local ring is checked there.

DART's "Noetherian" conjunct is exactly
what `Polynomial.isCM_of_isCM` wants, and it is inherited by `R[X]`. -/
@[dart_metaproperty]
theorem MP_12_P_117 : MP_12 P_117 := by
  dsimp [MP_12, P_117, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hnoeth, hCM⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsCohenMacaulayRing R := hCM
  exact ⟨inferInstance, inferInstance, Polynomial.isCM_of_isCM R⟩

/-- **Power series rings — TRUE.**  DART-unrecorded (`METAPROP_000014` has no record for
`PROP_000117`).

`R` Noetherian Cohen–Macaulay `⟹` `R⟦X⟧` Noetherian Cohen–Macaulay, with no extra hypotheses
(Matsumura, *Commutative Ring Theory*, Thm. 23.3; Bruns–Herzog, *Cohen–Macaulay Rings*, Thm. 2.1.9).
See `DartLean.PowerSeries.isCohenMacaulayRing_of_isCohenMacaulayRing`
(`DartLean/Slop/PowerSeries/PowerSeriesCohenMacaulay.lean`).

Neither a general flat-local criterion nor the description of the maximal ideals of `R⟦X⟧` as
`(𝔪, X)` is needed: as for `MP_14_P_116` (regular) and `MP_14_P_121` (Gorenstein), it suffices to check the
*maximal* ideals of `R⟦X⟧` (`isCohenMacaulayRing_iff`, PR #26218), and every maximal ideal `M` of
`R⟦X⟧` merely *contains* `X`; for such an `M`, `R⟦X⟧_M ⧸ (X)` is the localization of `R` at
`𝔭 = constantCoeff(M)` and `X` is a nonzerodivisor, so only the *regular-element* form of the
ascent is used — `quotient_span_regular_isCohenMacaulay_iff_isCohenMacaulay` (PR #26218,
Bruns–Herzog Thm. 2.1.3), which is already available. -/
@[dart_metaproperty]
theorem MP_14_P_117 : MP_14 P_117 := by
  dsimp [MP_14, P_117, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hnoeth, hCM⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsCohenMacaulayRing R := hCM
  exact ⟨inferInstance, inferInstance, PowerSeries.isCohenMacaulayRing_of_isCohenMacaulayRing R⟩

/-- **`MP_13` (adic completion) is TRUE for `P_117` (Cohen–Macaulay).**  DART-unrecorded.
`R̂_I` is Noetherian and flat over `R`; every maximal `M ⊆ R̂_I` is `𝔪 R̂_I` for a maximal
`𝔪 ⊇ I` of `R`, and Cohen–Macaulayness ascends along the flat local map `R_𝔪 → (R̂_I)_M` whose
closed fibre is a field (`isCohenMacaulayRing_adicCompletion`,
`DartLean/Slop/CommutativeAlgebra/CohenMacaulayCompletionIdeal.lean`).  No `I ≠ ⊤` hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_13_P_117 : MP_13 P_117 := by
  intro R _ I _ _ hR
  have := hR.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_117.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hnoeth, hCM⟩ := hR
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsCohenMacaulayRing R := hCM
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, isCohenMacaulayRing_adicCompletion I⟩

end DartLean
