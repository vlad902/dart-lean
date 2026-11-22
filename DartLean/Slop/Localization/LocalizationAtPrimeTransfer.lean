module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.Localization.Submodule

@[expose] public section

universe u

namespace DartLean

/-! # Transferring pointwise-at-primes properties along a localization

A large family of commutative-algebra properties in DART (`PROP_000116` regular, `PROP_000117`
Cohen–Macaulay, `PROP_000121` Gorenstein, and the same shape recurs for normal, reduced,
`(R_n)`/`(S_n)`, …) is *defined pointwise over the prime spectrum*: `R` has the property iff
`Localization.AtPrime p` has some local-ring property `Q` for every prime `p` of `R`.

For every such property, `MP_9` (localization) is automatic, and the only input is the classical
**prime correspondence** for a localization: primes `q` of `S⁻¹R` are in inclusion-preserving
bijection with the primes `p` of `R` disjoint from `S`, via `p = q ∩ R`, and the corresponding
local rings agree, `(S⁻¹R)_q ≃ R_p` (Atiyah–Macdonald, *Introduction to Commutative Algebra*,
Prop. 3.11(iv) + Cor. 3.13; Stacks [00CM](https://stacks.math.columbia.edu/tag/00CM)).

Mathlib already has the *ring* half of this as
`IsLocalization.localizationLocalizationAtPrimeIsoLocalization`; this file wraps it as a bare
`≃+*` and packages the resulting "`Q` at every prime of `R` ⟹ `Q` at every prime of `S⁻¹R`"
transfer, so that each `MP_9` proof of a pointwise property is a one-liner.

**Supports DART-unrecorded findings** (`MP_9` for `PROP_000116`/`PROP_000117`/
`PROP_000121`); the contents are generic and reusable. -/

/-- **Prime correspondence for a localization, at the level of local rings.**

For a prime `q` of `S⁻¹R` with contraction `p = q ∩ R` (i.e. `q.comap (algebraMap R (S⁻¹R))`),
the local ring `(S⁻¹R)_q` is canonically isomorphic to `R_p`: localizing at `S` and then at `q`
is the same as localizing `R` at `p` in one step, because `p` already contains `S` in its
complement.

This is just `IsLocalization.localizationLocalizationAtPrimeIsoLocalization` with the `R`-algebra
structure forgotten — the form wanted by every "property defined at each prime" transfer. -/
noncomputable def localizationAtPrimeComapRingEquiv {R : Type u} [CommRing R] (S : Submonoid R)
    (q : Ideal (Localization S)) [q.IsPrime] :
    Localization.AtPrime (q.comap (algebraMap R (Localization S))) ≃+* Localization.AtPrime q :=
  (IsLocalization.localizationLocalizationAtPrimeIsoLocalization S q).toRingEquiv

/-- **Transfer of a pointwise-at-primes property along a localization.**

If a local-ring property `Q` is invariant under ring isomorphism (out of a Noetherian source —
the mild hypothesis `IsCohenMacaulayLocalRing`'s transport lemma needs, and harmless for the
others since `R` is Noetherian in every application) and `Q` holds at every prime of `R`, then
`Q` holds at every prime of `Localization S`: pull `q` back to `p = q ∩ R` and use
`localizationAtPrimeComapRingEquiv`. -/
theorem forall_isPrime_localizationAtPrime_localization
    {R : Type u} [CommRing R] [IsNoetherianRing R] (S : Submonoid R)
    (Q : ∀ (A : Type u) [CommRing A], Prop)
    (hQ : ∀ {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A],
      (A ≃+* B) → Q A → Q B)
    (h : ∀ (p : Ideal R) [p.IsPrime], Q (Localization.AtPrime p))
    (q : Ideal (Localization S)) [q.IsPrime] : Q (Localization.AtPrime q) := by
  have : (q.comap (algebraMap R (Localization S))).IsPrime :=
    Ideal.comap_isPrime (algebraMap R (Localization S)) q
  exact hQ (localizationAtPrimeComapRingEquiv S q) (h _)

end DartLean
