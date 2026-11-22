module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_141.Def
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Products.PiSpectrumOpenEmbedding
public import Mathlib.Algebra.DualNumber
public import DartLean.Slop.Excellence.PolynomialRegularLocus

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_141` ("J-1")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000141`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000141`).

`PROP_000141` ("J-1") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_141.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_141 : MP_10 P_141 := MP_10_of_isMulCommutative P_141 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000141`).

`PROP_000141` ("J-1") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_141.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_141 : MP_8 P_141 := MP_8_of_isMulCommutative P_141 fun ⟨h, _⟩ ↦ h

/-- **The regular locus of a localization is the preimage of the regular locus of the base.**

The localization analogue of `regularLocus_eq_preimage` (`P_141/Def.lean`, stated there for a ring
*isomorphism*): for a prime `q` of `T := S⁻¹R`, the two localizations `T_q` and `R_{q ∩ R}`
coincide (`IsLocalization.localizationLocalizationAtPrimeIsoLocalization`), so `q` is a regular
point of `Spec T` exactly when its contraction is a regular point of `Spec R`. -/
theorem regularLocus_localization_eq_preimage {R : Type u} [CommRing R] (S : Submonoid R) :
    regularLocus (Localization S) =
      PrimeSpectrum.comap (algebraMap R (Localization S)) ⁻¹' regularLocus R := by
  ext q
  have e : Localization.AtPrime
      (Ideal.comap (algebraMap R (Localization S)) q.asIdeal) ≃+*
      Localization.AtPrime q.asIdeal :=
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization S q.asIdeal).toRingEquiv
  constructor
  · intro h
    have : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := h
    exact IsRegularLocalRing.of_ringEquiv e.symm
  · intro h
    have : IsRegularLocalRing
        (Localization.AtPrime (Ideal.comap (algebraMap R (Localization S)) q.asIdeal)) := h
    exact IsRegularLocalRing.of_ringEquiv e

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000141`).

"J-1 is stable under localization" — EGA IV 6.12.6; Matsumura, *Commutative Ring Theory*, §32
(the J-conditions); Stacks [07P5](https://stacks.math.columbia.edu/tag/07P5) *ff.*

`P_141` says the regular locus of `Spec R` is open.  By
`regularLocus_localization_eq_preimage` the regular locus of `Spec (S⁻¹R)` is the preimage of the
regular locus of `Spec R` under the continuous map `Spec (S⁻¹R) → Spec R`, so it is open by
`Continuous.preimage` — no J-condition theory is needed.

Note this is *strictly weaker* than the corresponding `MP_9` for `P_134` (J-2), which asks the same
of every finite-type algebra over the localization and therefore needs the descent of finite-type
algebras along `R → S⁻¹R`; that one is not attempted here.

`MP_9`'s `Nontrivial (Localization S)` side condition is not used: `Spec` of the zero ring is
empty, whose only subset `∅` is open. -/
@[dart_metaproperty]
theorem MP_9_P_141 : MP_9 P_141 := by
  dsimp [MP_9, P_141, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hopen⟩ := h
  refine ⟨inferInstance, ?_⟩
  rw [regularLocus_localization_eq_preimage S]
  exact hopen.preimage (PrimeSpectrum.continuous_comap _)

/-- **Any corner (`MP_7`).**  DART-unrecorded (`METAPROP_000007` has no record for
`PROP_000141`).

Free from `MP_9_P_141` via `MP_7_of_MP_9_of_isMulCommutative`: for a commutative `R` the corner
`eRe` is the localization `R[e⁻¹] ≅ R ⧸ (1 - e)` (`Corner.commAwayEquiv`), and `MP_9_P_141`
already shows the regular locus of a localization is the preimage of the regular locus
(`regularLocus_localization_eq_preimage`), hence open.

Note J-1 is precisely a property that is **not** inherited by arbitrary quotients (that is why
`PROP_000142`/`PROP_000134` — J-0/J-2 — exist as separate properties), so the quotient bridge
`MP_7_of_quotient_of_isMulCommutative` does not apply and only the localization bridge does.
Remaining obligation: on the zero ring `Spec R = ∅`, so `regularLocus R = ∅` is open. -/
@[dart_metaproperty]
theorem MP_7_P_141 : MP_7 P_141 := by
  refine MP_7_of_MP_9_of_isMulCommutative P_141 (fun ⟨h, _⟩ ↦ h) ?_ MP_9_P_141
  intro R _ hs
  have : Subsingleton R := hs
  have hcomm : IsMulCommutative R := ⟨⟨fun a b ↦ Subsingleton.elim _ _⟩⟩
  let : CommRing R := IsMulCommutative.instCommRing
  refine ⟨hcomm, ?_⟩
  change IsOpen (regularLocus R)
  rw [Set.eq_empty_of_isEmpty (regularLocus R)]
  exact isOpen_empty

/-! ### Quotients (`MP_4`) — **REFUTED** -/

/-- **A square-zero element that survives every localization empties the regular locus.**

If `x * x = 0` and every annihilator of `x` is nilpotent — so that `x` stays nonzero in every
localization `R_𝔮` — then no `R_𝔮` is a domain, hence none is a regular local ring
(`isDomain_of_isRegularLocalRing`, `MathlibPRs/PR28683`), i.e. `regularLocus R = ∅` and `R` is J-1
for the empty reason.

The intended instance is the ring of dual numbers `R = B[ε]` with `x = ε`, where
`Ann(ε) = (ε)` is nilpotent — see `P_141_dualNumber`. -/
theorem regularLocus_eq_empty_of_mul_self_eq_zero {R : Type u} [CommRing R] (x : R)
    (hx2 : x * x = 0) (hann : ∀ y : R, y * x = 0 → IsNilpotent y) :
    regularLocus R = ∅ := by
  ext q
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hq
  have hreg : IsRegularLocalRing (Localization.AtPrime q.asIdeal) := hq
  have : IsDomain (Localization.AtPrime q.asIdeal) := isDomain_of_isRegularLocalRing _
  have hsq : algebraMap R (Localization.AtPrime q.asIdeal) x *
      algebraMap R (Localization.AtPrime q.asIdeal) x = 0 := by
    rw [← map_mul, hx2, map_zero]
  have h0 : algebraMap R (Localization.AtPrime q.asIdeal) x = 0 := by
    rcases mul_eq_zero.mp hsq with h | h <;> exact h
  obtain ⟨s, hs⟩ := (IsLocalization.map_eq_zero_iff (Ideal.primeCompl q.asIdeal)
    (Localization.AtPrime q.asIdeal) x).mp h0
  obtain ⟨n, hn⟩ := hann s hs
  exact s.property (q.isPrime.mem_of_pow_mem n (hn ▸ q.asIdeal.zero_mem))

/-- **The dual numbers `B[ε]` over any commutative ring are J-1**, vacuously: the regular locus of
`Spec B[ε]` is *empty*, because `ε` is a nonzero square-zero element of every localization
(`y * ε = 0` forces `y.fst = 0`, i.e. `y ∈ (ε)`, which is nilpotent and so contained in every
prime).  This is the upstairs half of the `MP_4` refutation (`not_MP_4_P_141`). -/
theorem P_141_dualNumber (B : Type u) [CommRing B] : P_141.left (TrivSqZeroExt B B) := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus (TrivSqZeroExt B B))
  have hempty : regularLocus (TrivSqZeroExt B B) = ∅ := by
    refine regularLocus_eq_empty_of_mul_self_eq_zero (TrivSqZeroExt.inr (1 : B)) ?_ ?_
    · exact TrivSqZeroExt.inr_mul_inr B 1 1
    · intro y hy
      have h := congrArg TrivSqZeroExt.snd hy
      rw [TrivSqZeroExt.snd_mul, TrivSqZeroExt.snd_inr, TrivSqZeroExt.fst_inr,
        TrivSqZeroExt.snd_zero] at h
      have hfst : y.fst = 0 := by simpa using h
      have hy' : y = TrivSqZeroExt.inr y.snd := by
        apply TrivSqZeroExt.ext
        · simpa using hfst
        · simp
      exact ⟨2, by rw [hy', sq, TrivSqZeroExt.inr_mul_inr B]⟩
  rw [hempty]
  exact isOpen_empty

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **The quotient of `∏ᵢRᵢ` by the `j`-th complementary idempotent is `R j`.**  `Ideal.mk_ker`
composed with `PiSpec.ker_evalRingHom`: the kernel of the `j`-th coordinate projection is exactly
`(1 - idem R j)`, and the projection is surjective. -/
noncomputable def quotientOneSubIdemEquiv {ι : Type u} (R : ι → Type u) [∀ i, CommRing (R i)]
    (j : ι) : ((∀ i, R i) ⧸ Ideal.span {(1 : ∀ i, R i) - PiSpec.idem R j}) ≃+* R j :=
  (Ideal.quotEquivOfEq (PiSpec.ker_evalRingHom (R := R) j).symm).trans
    (RingHom.quotientKerEquivOfSurjective (PiSpec.evalRingHom_surjective j))

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000141`).

J-1 asks that `regularLocus R` — a *stalk-local* locus — be open, so this is exactly the shape
`isOpen_primeLocus_of_completeIdempotents` (`DartLean/Slop/CommutativeAlgebra/PrimeLocusIdempotentSplit.lean`) was
built for.  The coordinate idempotents `idem R i` of a **finite** product sum to `1`
(`PiSpec.sum_idem`), hence cover `Spec (∏ᵢRᵢ)` by the clopen pieces `Spec ((∏ᵢRᵢ) ⧸ (1 - idem R i))`,
and the stalks match because `(∏ᵢRᵢ) ⧸ (1 - idem R i)` is the localization away from `idem R i`
(`IdemSplit.nonempty_localizationAtPrime_ringEquiv`).  Each piece is `R i` itself
(`quotientOneSubIdemEquiv`), whose regular locus is open by hypothesis, and openness transports
along a ring isomorphism as a `comap`-preimage (`regularLocus_eq_preimage`, `P_141/Def.lean`).

`Finite ι` is used exactly once, for `PiSpec.sum_idem`.  See the `MP_6` note at the end of this
file: the statement is **false** without it. -/
@[dart_metaproperty]
theorem MP_5_P_141 : MP_5.{u} P_141 := by
  classical
  dsimp [MP_5, P_141, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  cases nonempty_fintype ι
  change IsOpen (regularLocus (∀ i, R i))
  rw [regularLocus_eq_primeLocus]
  refine isOpen_primeLocus_of_completeIdempotents
    (Q := fun A _ => IsRegularLocalRing A)
    (fun e hA => haveI := hA; _root_.IsRegularLocalRing.of_ringEquiv e)
    (PiSpec.idem R) (fun i => PiSpec.idem_isIdempotentElem i) (PiSpec.sum_idem R) (fun j => ?_)
  change IsOpen (regularLocus _)
  rw [regularLocus_eq_preimage (quotientOneSubIdemEquiv R j).symm]
  exact (h j).preimage (PrimeSpectrum.continuous_comap _)

/-- **The always-open part of the regular locus of an arbitrary product.**  For *any* index type,
each coordinate embedding `Spec (R j) ↪ Spec (∏ᵢRᵢ)` is an **open** embedding onto the basic open
`D(idem R j)` (`PiSpec.isOpenEmbedding_comap_evalRingHom`,
`DartLean/Slop/Products/PiSpectrumOpenEmbedding.lean`), so the union of the images of the factors' regular
loci is an open subset of the product's regular locus — with no finiteness whatsoever.

It is *not* enough for `MP_6 P_141`: the displayed union only covers the
part of `Spec (∏ᵢRᵢ)` lying in some `D(idem R i)`, and for an infinite `ι` there are primes
containing **every** coordinate idempotent.  Those are the entire obstruction
(`not_MP_6_P_141`). -/
theorem isOpen_iUnion_image_regularLocus {ι : Type u} (R : ι → Type u) [∀ i, CommRing (R i)]
    (h : ∀ i, IsOpen (regularLocus (R i))) :
    IsOpen (⋃ i, PrimeSpectrum.comap (Pi.evalRingHom R i) '' regularLocus (R i)) ∧
      (⋃ i, PrimeSpectrum.comap (Pi.evalRingHom R i) '' regularLocus (R i)) ⊆
        regularLocus (∀ i, R i) :=
  ⟨isOpen_iUnion fun i => (PiSpec.isOpenEmbedding_comap_evalRingHom i).isOpenMap _ (h i),
    Set.iUnion_subset fun i => PiSpec.image_regularLocus_subset i⟩

/-! ## A field witness (`P_141_of_field`) and the Morita/matrix columns -/

/-- **The regular locus of a field is all of `Spec`.**  The only prime of a field `K` is `⊥`, and
every element outside a prime ideal is nonzero, hence a unit; so `Ideal.primeCompl p ≤
IsUnit.submonoid K` and `IsLocalization.atUnits` identifies `Localization.AtPrime p` with `K`
itself.  A field is a local principal ideal domain, hence a regular local ring (Mathlib's
`instance [IsLocalRing R] [IsDomain R] [IsPrincipalIdealRing R] : IsRegularLocalRing R`). -/
theorem regularLocus_eq_univ_of_field (K : Type u) [Field K] : regularLocus K = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  change IsRegularLocalRing (Localization.AtPrime p.asIdeal)
  have hunits : Ideal.primeCompl p.asIdeal ≤ IsUnit.submonoid K := by
    intro x hx
    have hx0 : x ≠ 0 := fun h => hx (h ▸ p.asIdeal.zero_mem)
    exact hx0.isUnit
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.atUnits K (Ideal.primeCompl p.asIdeal)
      (S := Localization.AtPrime p.asIdeal) hunits).toRingEquiv

/-- **A field is J-1**: its regular locus is everything (`regularLocus_eq_univ_of_field`), and
`Set.univ` is open. -/
theorem P_141_of_field (K : Type u) [Field K] : P_141.left K := by
  refine ⟨inferInstance, ?_⟩
  change IsOpen (regularLocus K)
  rw [regularLocus_eq_univ_of_field K]
  exact isOpen_univ

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000141`).  **No Noetherian hypothesis is needed.**

`DartLean/Slop/Excellence/PolynomialRegularLocus.lean` proves the *exact* description of the regular locus
of a polynomial ring (`regularLocus_polynomial`):

`Reg(Spec R[X]) = π ⁻¹' Reg(Spec R)`,  `π = PrimeSpectrum.comap (C : R →+* R[X])`,

so openness transports formally along the continuous map `π`.  The two inclusions:

* **ascent** (`isRegularLocalRing_localizationAtPrime_polynomial`) is the *pointwise* content of
  Mathlib's `Polynomial.isRegularRing_of_isRegularRing` — that proof uses the regularity of `R`
  only at the single prime `𝔭 ∩ R`, never globally.  Conceptually the fibre of `R[X]` over `𝔮` is
  the honest polynomial ring `κ(𝔮)[X]`, a PID and hence regular.
* **descent** (`isRegularLocalRing_localizationAtPrime_of_map_C`) goes through the *extended*
  prime `𝔮[X] ⊆ 𝔭`: `R[X]_{𝔮[X]}` is a localization of the regular local ring `R[X]_𝔭` (Serre,
  `MathlibPRs/PR29802`), and `R_𝔮 → R[X]_{𝔮[X]}` is a faithfully flat local map whose closed fibre
  is the *field* `κ(𝔮)(X)`, so regularity descends by the new
  `isRegularLocalRing_of_faithfullyFlat_of_map_maximalIdeal`
  (`DartLean/Slop/Excellence/FlatRegularLocusDescent.lean`).  Choosing `𝔮[X]` is what avoids the general
  homological flat-local descent theorem (Matsumura 23.7 (i)), which is still not available:
  with a field closed fibre the embedding-dimension inequality is elementary, being just
  `Ideal.comap_map_eq_self_of_faithfullyFlat` plus Nakayama.

Noetherianity never has to be assumed: `IsRegularLocalRing` bundles `IsNoetherianRing`, and on the
descent side Noetherianity of `R_𝔮` is *deduced* from that of `R[X]_{𝔮[X]}`
(`isNoetherianRing_of_faithfullyFlat`).

**Sharp contrast with the power series column**: `MP_14 P_141` is **false**
(`not_MP_14_P_141`) — for `R⟦X⟧` the fibre over `𝔮` is `S⁻¹(R⧸𝔮)⟦X⟧`, not `κ(𝔮)⟦X⟧`, and `V(X)` has empty
interior, so nothing like the equality above holds.  This is a genuine `MP_12`/`MP_14` divergence,
not a formalization gap. -/
@[dart_metaproperty]
theorem MP_12_P_141 : MP_12 P_141 := by
  dsimp [MP_12, P_141, RingProperty.left]
  intro R _ h
  obtain ⟨hcomm, hopen⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine ⟨inferInstance, ?_⟩
  rw [regularLocus_polynomial R]
  exact hopen.preimage (PrimeSpectrum.continuous_comap _)

end DartLean
