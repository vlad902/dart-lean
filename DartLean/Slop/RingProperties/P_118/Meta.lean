module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_118.Def
public import DartLean.Slop.Products.PiSpectrum
public import DartLean.Slop.Products.PiNormalRing
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Tactic.Continuity.Init

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_118` ("normal")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000118`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000118`).

"Normality is preserved by localization" — Stacks
[037C](https://stacks.math.columbia.edu/tag/037C) (a localization of a normal ring is normal); see
also Matsumura, *Commutative Ring Theory*, §9.  With `P_118` spelled out à la Stacks
[037B](https://stacks.math.columbia.edu/tag/037B) — *every* localization at a prime is an
integrally closed domain — the proof is pure **prime correspondence** and needs no new
commutative algebra at all:

given a prime `q` of `T := Localization S`, let `p := q.comap (algebraMap R T)`, a prime of `R`
(automatically disjoint from `S`).  Then `T_q` and `R_p` are the *same* localization of `R`:
Mathlib's `IsLocalization.localizationLocalizationAtPrimeIsoLocalization` supplies
`Localization.AtPrime p ≃ₐ[R] Localization.AtPrime q` directly ("localization of a localization is
a localization", `Mathlib/RingTheory/Localization/LocalizationLocalization.lean`).  The hypothesis
on `R` applied at `p` therefore transports along that isomorphism to `q`, via
`RingEquiv.isDomain_iff` and `IsIntegrallyClosed.of_equiv`.

The `Nontrivial (Localization S)` hypothesis of `MP_9` is **not used**: if `0 ∈ S` then `T` is the
zero ring, which has no primes at all, so the condition holds vacuously.  Unlike `P_127`
("normal domain"), `P_118` imposes nothing on `R` itself — only on its local rings — which is
precisely why no nonzerodivisor hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_9_P_118 : MP_9 P_118 := by
  dsimp [MP_9, P_118, RingProperty.left]
  intro R _ M _ h
  obtain ⟨hcomm, hp⟩ := h
  refine ⟨inferInstance, ?_⟩
  intro q hq
  obtain ⟨hdom, hic⟩ := hp (q.comap (algebraMap R (Localization M)))
  let e : Localization.AtPrime (q.comap (algebraMap R (Localization M))) ≃+*
      Localization.AtPrime q :=
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization M q).toRingEquiv
  exact ⟨e.toMulEquiv.isDomain_iff.mp hdom, IsIntegrallyClosed.of_equiv e⟩

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000118`).

`PROP_000118` ("normal") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_118.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_118 : MP_10 P_118 := MP_10_of_isMulCommutative P_118 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000118`).

`PROP_000118` ("normal") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_118.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_118 : MP_8 P_118 := MP_8_of_isMulCommutative P_118 fun ⟨h, _⟩ ↦ h


/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000118`).

Free from `MP_9_P_118` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`).

The *quotient* route would not work — a quotient of a normal ring is very far from normal
(`k[x,y] ↠ k[x,y]/(y² - x³)`) — so the localization description of a commutative corner is
essential here, not merely convenient.  The one extra ingredient the bridge needs is that
`P_118` holds on the **zero ring** (the `e = 0` corner): the zero ring has no primes at all
(`PrimeSpectrum` is empty), so the condition is vacuous. -/
@[dart_metaproperty]
theorem MP_7_P_118 : MP_7 P_118 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_118 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_118
  intro R _ hs
  have : Subsingleton R := hs
  have hcomm : IsMulCommutative R := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ?_⟩
  intro p hp
  exact isEmptyElim (⟨p, hp⟩ : PrimeSpectrum R)

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000118`).

`P_118`'s predicate is purely local: *every* localization at a prime is an integrally closed
domain, with no global (Noetherian-style) conjunct.  For a finite product every prime `P` of
`∏ᵢRᵢ` avoids one coordinate idempotent `Pi.single j 1` (the idempotents sum to `1`), and then the
`j`-th projection identifies `(∏ᵢRᵢ)_P` with `(R j)_𝔭` — see
`DartLean/Slop/Products/PiSpectrum.lean` (`PiSpec.forall_localizationAtPrime`).  Both conjuncts are
isomorphism-invariant, so they transport. -/
@[dart_metaproperty]
theorem MP_5_P_118 : MP_5.{u} P_118 := by
  classical
  dsimp [MP_5, P_118, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  intro P hP
  refine PiSpec.forall_localizationAtPrime (Q := fun A _ => IsDomain A ∧ IsIntegrallyClosed A)
    R ?_ (fun j p hp => h j p) P
  rintro A B _ _ e ⟨hdom, hic⟩
  have := hic
  exact ⟨e.toMulEquiv.isDomain_iff.mp hdom, IsIntegrallyClosed.of_equiv e⟩

/-- **Arbitrary products — TRUE.**  DART-unrecorded (`METAPROP_000006` has no record for
`PROP_000118`).

`MP_5` above rests on `PiSpec.exists_idem_notMem`: a prime of a *finite* product misses one of the
coordinate idempotents, because they sum to `1`.  For an infinite index type that fails, and
`Spec (∏ᵢRᵢ)` acquires a "residual" prime for each non-principal ultrafilter `𝒰` on `ι` — the
`Spec (∏_ℕ 𝔽₂) ≅ βℕ` phenomenon.  At such a prime the local ring is a localization of the
**ultraproduct** `∏ᵢRᵢ/𝒰`, not of any single factor, so the `MP_5` route is unavailable in
principle, and the expected proof is model-theoretic ("integrally closed domain" is axiomatizable
by one first-order sentence per degree, so Łoś's theorem transfers it to the ultraproduct stalks).

`DartLean/Slop/Products/PiNormalRing.lean` **avoids the model theory** by hand-axiomatizing normality
directly, in a localization-free form that a direct product manifestly preserves
(`NormalElt.normal_iff`):

* `NormalElt.LocDomainElt` — `∀ a b, ab = 0 → ∃ u v, u + v = 1 ∧ ua = 0 ∧ vb = 0`, i.e. the
  annihilators of a zero-divisor pair are **comaximal**.  This is exactly "`R_𝔭` is a domain for
  every prime `𝔭`" (`a/1·b/1 = 0` in `R_𝔭` forces `Ann a ⊄ 𝔭` or `Ann b ⊄ 𝔭`).
* `NormalElt.LocIntClosedElt` — whenever `αⁿ + ∑_{j<n} cⱼαʲβⁿ⁻ʲ = 0` with `n ≥ 1`, there are
  `u v z` with `u + v = 1`, `uα = zβ`, `vβ = 0`, i.e. the colon ideal `(βR : α)` and `Ann β` are
  **comaximal**.  This is exactly "if `α/β` is integral over `R_𝔭` then `β ∣ α` in `R_𝔭`, for
  every `𝔭`" (Stacks [037B](https://stacks.math.columbia.edu/tag/037B); the homogeneous equation
  is `(f.scaleRoots β).eval α = 0` for the monic `f = Xⁿ + ∑ cⱼXʲ`).

Both are `∀∃` sentences over the *elements* of `R` with no quantification over ideals, so
`NormalElt.locDomainElt_pi` / `NormalElt.locIntClosedElt_pi` prove them for `∏ᵢRᵢ` by one
coordinatewise `Classical.choice` — no bound on `ι`, no chain condition, no `∑ eᵢ = 1`.  This is
the `PiOre.lean` mechanism applied to a property that looked ideal-lattice-shaped.

The nontrivial half is `NormalElt.normal_iff`'s `←` direction, i.e. that the two schemas really do
imply normality; the denominator-clearing there is `NormalElt.dvd_of_locIntClosedElt` (put `a`
and `b` over a common denominator, clear the coefficients' denominators, then descend the
resulting equation from `R_𝔭` back to `R`), with `NormalElt.key_mul` bridging `IntEq` and
Mathlib's `IsIntegral`/`IsIntegrallyClosed` over `Frac(R_𝔭)`. -/
@[dart_metaproperty]
theorem MP_6_P_118 : MP_6.{u} P_118 := by
  classical
  dsimp [MP_6, P_118, RingProperty.left]
  intro ι _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  exact NormalElt.normalPred_pi (T := R) (fun i => h i)

open Polynomial IsLocalRing Ideal in
/-- **`R` normal `⟹` `R[X]` normal**, stated directly on `P_118`'s predicate.

Stacks [030A](https://stacks.math.columbia.edu/tag/030A) gives the domain case
(`IsIntegrallyClosed R[X]` for an integrally closed domain `R`, a Mathlib instance); the general
normal-ring case reduces to it by the **same prime-correspondence plumbing** that
`Polynomial.isRegularRing_of_isRegularRing` (Mathlib) and `Polynomial.isCM_of_isCM` (PR #28599)
use: for a prime `𝔮` of `R[X]` with `q := 𝔮 ∩ R`,

* `S := (R_q)[X]` is the localization of `R[X]` at `C(R \ q)` (`Polynomial.isLocalization`);
* `𝔮S` is prime in `S` and `(R[X])_𝔮 ≃ S_{𝔮S}`
  (`IsLocalization.isLocalization_isLocalization_atPrime_isLocalization`);
* `R_q` is an integrally closed domain by hypothesis, hence so is `S` (Stacks 030A), hence so is
  its localization `S_{𝔮S}` at a prime (`isIntegrallyClosed_of_isLocalization`, using
  `Ideal.primeCompl_le_nonZeroDivisors`).

Note this needs **no** Noetherian hypothesis, unlike the Cohen–Macaulay/Gorenstein cases. -/
theorem isNormalRingPred_polynomial (R : Type u) [CommRing R]
    (h : ∀ (p : Ideal R) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p)) :
    ∀ (p : Ideal R[X]) [p.IsPrime],
      IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  intro p hp
  let q := p.comap (C : R →+* R[X])
  have : q.IsPrime := comap_isPrime C p
  obtain ⟨hdq, hicq⟩ := h q
  have _ : IsDomain (Localization.AtPrime q) := hdq
  have _ : IsIntegrallyClosed (Localization.AtPrime q) := hicq
  let S := (Localization.AtPrime q)[X]
  let pc := Submonoid.map (C : R →+* R[X]).toMonoidHom q.primeCompl
  let _ : Algebra R[X] S := Polynomial.algebra R (Localization.AtPrime q)
  have : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap R[X] S)
  have disj : Disjoint (pc : Set R[X]) (p : Set R[X]) := by
    simpa [pc, q] using! Set.disjoint_image_left.mpr
      (Set.disjoint_compl_left_iff_subset.mpr (fun _ a ↦ a))
  have : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ ‹_› disj
  have : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ ‹_› disj).symm
  have _ : IsDomain S := inferInstanceAs (IsDomain (Localization.AtPrime q)[X])
  have _ : IsIntegrallyClosed S := inferInstanceAs (IsIntegrallyClosed (Localization.AtPrime q)[X])
  have hdS : IsDomain (Localization.AtPrime pS) := inferInstance
  have hicS : IsIntegrallyClosed (Localization.AtPrime pS) :=
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime pS) pS.primeCompl
      pS.primeCompl_le_nonZeroDivisors
  let e : Localization.AtPrime pS ≃+* Localization.AtPrime p :=
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime pS)
      (Localization.AtPrime p)).toRingEquiv
  have := hicS
  exact ⟨e.toMulEquiv.isDomain_iff.mp hdS,
    IsIntegrallyClosed.of_equiv (R := Localization.AtPrime pS) e⟩

/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000118`).

"`R` normal `⟹` `R[X]` normal" — Stacks [030A](https://stacks.math.columbia.edu/tag/030A)
(Lemma 10.37.4, "`R` a normal domain `⟹` `R[x]` a normal domain") combined with the
localization description of normality, Stacks
[037B](https://stacks.math.columbia.edu/tag/037B); Matsumura, *Commutative Ring Theory*, §9.  See
`isNormalRingPred_polynomial` above for the proof and for why no Noetherian hypothesis is needed. -/
@[dart_metaproperty]
theorem MP_12_P_118 : MP_12 P_118 := by
  dsimp [MP_12, P_118, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hp⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, isNormalRingPred_polynomial R hp⟩

/-! ### Power series (`METAPROP_000014`) — **REFUTED.**

**Formalized**: `not_MP_14_P_118` in `MetaRefutations.lean` (the witness is the rank-`ω` valuation domain `R_100099.V` (`ValuationPowerSeriesNotNormal.lean`), not a rank-2 one).

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000118`).

The two columns diverge: `MP_12 P_118` is true (above), `MP_14 P_118` is **false**, with the same
witness that refutes `MP_14 P_127` ("normal domain"), namely `not_MP_14_P_127`.

*Summary.*  Ohm, *Some counterexamples related to integral closure in `D[[x]]`*, Trans. Amer. Math.
Soc. **122** (1966) 321–333, Thm. 0.1: for `D` an integrally closed domain, `D⟦x⟧` integrally
closed forces `⋂_i aⁱD = 0` for every nonunit `a ∈ D`.  A **rank-2 valuation domain `V`** violates
this (take `a` a nonunit outside the height-one prime `P`; then `⋂_i aⁱV ⊇ P ≠ 0`), and Ohm cites
exactly this case in his opening paragraph.

`V` satisfies `P_118` — localizations of a valuation domain at primes are valuation domains, hence
integrally closed domains — while `V⟦X⟧` does not: `V⟦X⟧` is a *domain*, and a domain all of whose
localizations at primes are integrally closed is itself integrally closed (`R = ⋂_𝔪 R_𝔪` inside
`Frac R`, Stacks [037B](https://stacks.math.columbia.edu/tag/037B)), contradicting Ohm.

Not Lean-formalized (a rank-2 valuation domain plus Ohm's argument is a large project for a fact
that is not in doubt).  Anything asserting `MP_14 P_118` is false. -/

/-- **`MP_11` ("is local") is TRUE for `P_118` (normal).**  DART-unrecorded.  `P_118 (R_𝔭)` applied
at the maximal ideal `𝔪` of the local ring `R_𝔭` says `(R_𝔭)_𝔪` is a normal domain, and
`(R_𝔭)_𝔪 ≅ R_𝔭` because everything outside `𝔪` is already a unit
(`IsLocalization.atUnits`).  So every `R_𝔭` is a normal domain, which is `P_118 R`. -/
@[dart_metaproperty]
theorem MP_11_P_118 : MP_11 P_118 := by
  dsimp only [MP_11]
  intro R _ _ H
  refine ⟨⟨⟨mul_comm⟩⟩, fun p hp => ?_⟩
  obtain ⟨_, hH⟩ := @H p hp
  let L := Localization.AtPrime p
  have hm : (IsLocalRing.maximalIdeal L).IsPrime := (IsLocalRing.maximalIdeal.isMaximal L).isPrime
  obtain ⟨hd, hic⟩ := @hH (IsLocalRing.maximalIdeal L) hm
  let e : L ≃+* Localization.AtPrime (IsLocalRing.maximalIdeal L) :=
    (IsLocalization.atUnits L (IsLocalRing.maximalIdeal L).primeCompl
      (S := Localization.AtPrime (IsLocalRing.maximalIdeal L))
      (fun y hy => (IsLocalRing.notMem_maximalIdeal.mp hy : IsUnit y))).toRingEquiv
  exact ⟨e.isDomain_iff.mpr hd, IsIntegrallyClosed.of_equiv e.symm⟩

end DartLean
