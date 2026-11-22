module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_121.Def
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.PowerSeries.PowerSeriesGorenstein
public import DartLean.Slop.CommutativeAlgebra.GorensteinCompletionIdeal
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import MathlibPRs.PR33377.RingTheory.Gorenstein.Polynomial

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_121` ("Gorenstein")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000121`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000121`).

`PROP_000121` ("Gorenstein") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_121.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_121 : MP_10 P_121 := MP_10_of_isMulCommutative P_121 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000121`).

`PROP_000121` ("Gorenstein") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_121.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_121 : MP_8 P_121 := MP_8_of_isMulCommutative P_121 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000121`).

"A localization of a Gorenstein ring is Gorenstein" — Bass, *On the ubiquity of Gorenstein rings*
(Math. Z. 82, 1963), §1; Bruns–Herzog, *Cohen–Macaulay Rings*, Cor. 3.1.20 / §3.1; Stacks
[0DW9](https://stacks.math.columbia.edu/tag/0DW9) (Gorenstein is preserved by localization).

As with `P_116` (regular) and `P_118` (normal), the definition in play is already *pointwise over
primes* — PR #31884's `IsGorensteinRing R ↔ ∀ p prime, IsGorensteinLocalRing (Localization.AtPrime
p)` (`isGorensteinRing_def`) — so no injective-dimension theory is needed here, only prime
correspondence:

* Noetherianness of `Localization M` is `IsLocalization.isNoetherianRing` (an instance), giving
  DART's extra conjunct;
* for a prime `q` of `T := Localization M`, put `p := q.comap (algebraMap R T)`; then
  `IsLocalization.localizationLocalizationAtPrimeIsoLocalization` gives `R_p ≃+* T_q`, and the
  hypothesis at `p` transports along it by `IsGorensteinLocalRing.of_ringEquiv` (PR #31884).

This is a general pattern: **every DART property phrased as "all localizations at primes are
(local property) X" is automatically `MP_9`**, because localizing a localization at a prime is
again a localization of the base at a prime.  `P_116`, `P_118`, `P_121` and `P_133` all fall to it;
DART records `MP_9` only for `PROP_000133`.

`MP_9`'s `Nontrivial (Localization M)` side condition is not used: the zero ring has no primes. -/
@[dart_metaproperty]
theorem MP_9_P_121 : MP_9 P_121 := by
  dsimp [MP_9, P_121, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hnoeth, hG⟩ := h
  have hnoethT : IsNoetherianRing (Localization M) :=
    IsLocalization.isNoetherianRing M (Localization M) hnoeth
  refine ⟨inferInstance, hnoethT, (isGorensteinRing_def _).mpr ?_⟩
  intro q hq
  have : IsGorensteinLocalRing
      (Localization.AtPrime (q.comap (algebraMap R (Localization M)))) :=
    (isGorensteinRing_def R).mp hG _ inferInstance
  exact IsGorensteinLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M q).toRingEquiv

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000121`).

Free from `MP_9_P_121` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`), and Gorensteinness is
stable under localization (Bass; Bruns–Herzog, *Cohen–Macaulay Rings*, §3.1).

As for `P_116`/`P_117`, the *quotient* route is unavailable (a quotient of a Gorenstein ring is
in general not even Cohen–Macaulay), so the localization description of the corner is what makes
this work.  Remaining obligation: `P_121` on the zero ring (`e = 0`) — Noetherian, no primes. -/
@[dart_metaproperty]
theorem MP_7_P_121 : MP_7 P_121 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_121 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_121
  intro R _ hs
  have : Subsingleton R := hs
  have hcomm : IsMulCommutative R := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, inferInstance, ?_⟩
  exact (isGorensteinRing_def R).mpr fun p hp ↦ isEmptyElim (⟨p, hp⟩ : PrimeSpectrum R)

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000121`).

Noetherianity of a finite product is Mathlib's `Pi` instance; the Gorenstein conjunct is
stalk-local by construction, and every prime `P` of `∏ᵢRᵢ` misses a coordinate idempotent, so
`(∏ᵢRᵢ)_P ≃+* (R j)_𝔭` for a prime `𝔭` of one factor
(`PiSpec.forall_localizationAtPrime`, `DartLean/Slop/Products/PiSpectrum.lean`). -/
@[dart_metaproperty]
theorem MP_5_P_121 : MP_5.{u} P_121 := by
  classical
  dsimp [MP_5, P_121, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  have : ∀ i, IsNoetherianRing (R i) := fun i => (h i).1
  refine ⟨PiSpec.isMulCommutative_pi hcomm, inferInstance, ?_⟩
  refine (isGorensteinRing_def _).mpr fun P hP => ?_
  have := hP
  refine PiSpec.forall_localizationAtPrime (Q := fun A _ => IsGorensteinLocalRing A) R ?_ ?_ P
  · intro A B _ _ e hA
    have := hA
    exact IsGorensteinLocalRing.of_ringEquiv e
  · intro j p hp
    exact (h j).2.isGorenstein_localize p hp

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000121`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000121` ("Gorenstein") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_121.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence Gorenstein), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000121`).

"If `A` is Gorenstein then so are `A[X]` and `A[[X]]`" — H. Matsumura, *Commutative Ring
Theory*, Cambridge Stud. Adv. Math. 8 (1986), **Theorem 23.5, p. 181** (also Exercise 18.3);
Matsumura's "Gorenstein ring" (p. 145) is Noetherian with Gorenstein localizations at maximal
ideals, i.e. exactly `P_121`.

Both conjuncts hold: `IsNoetherianRing R[X]` is the Hilbert basis theorem,
and `IsGorensteinRing R[X]` is `Polynomial.isGorensteinRing_of_isGorensteinRing` (mathlib
PR #33377, `MathlibPRs/PR33377/RingTheory/Gorenstein/Polynomial.lean`), proved by the same
localization argument used for `MP_12_P_117`.
-/
@[dart_metaproperty]
theorem MP_12_P_121 : MP_12 P_121 := by
  dsimp [MP_12, P_121, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hnoeth, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsGorensteinRing R := hG
  exact ⟨inferInstance, inferInstance, Polynomial.isGorensteinRing_of_isGorensteinRing R⟩

/-- **Power series rings — TRUE.**  DART-unrecorded (`METAPROP_000014` has no record for
`PROP_000121`).

`R` Noetherian Gorenstein `⟹` `R⟦X⟧` Noetherian Gorenstein, with no extra hypotheses:
"If `A` is Gorenstein then so are `A[X]` and `A[[X]]`" — H. Matsumura, *Commutative Ring Theory*,
Cambridge Stud. Adv. Math. 8 (1986), **Theorem 23.5, p. 181**.  Matsumura's proof is the fibre
argument (every maximal `M ⊇ X`, fibre `κ(𝔭)⟦X⟧` regular, then Thm. 23.4).  See `DartLean.PowerSeries.isGorensteinRing_of_isGorensteinRing`
(`DartLean/Slop/PowerSeries/PowerSeriesGorenstein.lean`).

The *general* flat-local criterion (Matsumura Thm. 23.4) is not needed.  As for `MP_14_P_116` (regular), it suffices to check the *maximal* ideals of `R⟦X⟧`
(`isGorensteinRing_iff`, PR #32035), and every maximal ideal `M` of `R⟦X⟧` contains `X`; for such
an `M`, `R⟦X⟧_M ⧸ (X)` is the localization of `R` at `𝔭 = constantCoeff(M)` and `X` is a
nonzerodivisor, so only the *regular-element* form of the ascent is used —
`isGorensteinLocalRing_of_quotient_span_singleton` (`DartLean/Slop/CommutativeAlgebra/GorensteinQuotient.lean`,
Bruns–Herzog Prop. 3.1.19(b)), which is Rees' change-of-rings theorem for injective dimension and
*is* available in Mathlib as `injectiveDimension_quotSMulTop_succ_eq_injectiveDimension`
(PR #32098). -/
@[dart_metaproperty]
theorem MP_14_P_121 : MP_14 P_121 := by
  dsimp [MP_14, P_121, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hnoeth, hG⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsGorensteinRing R := hG
  exact ⟨inferInstance, inferInstance, PowerSeries.isGorensteinRing_of_isGorensteinRing R⟩

/-- **`MP_13` (adic completion) is TRUE for `P_121` (Gorenstein).**  DART-unrecorded.  `R̂_I` is
Noetherian and flat over `R`; every maximal `M ⊆ R̂_I` is `𝔪 R̂_I` for a maximal `𝔪 ⊇ I`, and
`R_𝔪 → (R̂_I)_M` is flat local with trivial closed fibre and the same residue field, so for a
regular system of parameters `rs` of `R_𝔪` the quotients `R_𝔪 ⧸ (rs)` and `(R̂_I)_M ⧸ (rs)` agree;
Gorensteinness passes along regular sequences (`isGorensteinRing_adicCompletion`,
`DartLean/Slop/CommutativeAlgebra/GorensteinCompletionIdeal.lean`).  No `I ≠ ⊤` hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_13_P_121 : MP_13 P_121 := by
  intro R _ I _ _ hR
  have := hR.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_121.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, hnoeth, hG⟩ := hR
  have _ : IsNoetherianRing R := hnoeth
  have _ : IsGorensteinRing R := hG
  exact ⟨⟨⟨mul_comm⟩⟩, inferInstance, isGorensteinRing_adicCompletion I⟩

end DartLean
