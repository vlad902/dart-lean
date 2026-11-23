module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_132.Def
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.RingProperties.P_131.Meta
public import DartLean.Slop.Framework.PolynomialFiniteType

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_132` ("universally catenary")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center), `METAPROP_000008` (full corners) or `METAPROP_000009`
(localizations) for `PROP_000132`; the declarations below are findings,
*suggestions* for DART rather than
corrections of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000132`).

`PROP_000132` ("universally catenary") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_132.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_132 : MP_10 P_132 := MP_10_of_isMulCommutative P_132 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000132`).

`PROP_000132` ("universally catenary") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_132.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_132 : MP_8 P_132 := MP_8_of_isMulCommutative P_132 fun ⟨h, _⟩ ↦ h

/-! ### Localizations -/

/-- **A localization of a universally catenary ring is universally catenary.**  Stacks
[00NM](https://stacks.math.columbia.edu/tag/00NM) plus
[00QO](https://stacks.math.columbia.edu/tag/00QO); Matsumura, *Commutative Ring Theory*, §31.

Let `A` be a finite-type `R'`-algebra, `R' = M⁻¹R`.  Spreading `A` out over `R`
(`exists_subalgebra_finiteType_isLocalization`) writes `A` as a localization of a finite-type
`R`-subalgebra `B ⊆ A`.  Since `R` is universally catenary, `Spec B` is catenary; and catenarity
passes to localizations (`isCatenaryOrder_of_isLocalization`, `P_131/Meta.lean`), so `Spec A` is
catenary too. -/
theorem IsUniversallyCatenaryRing.of_isLocalization {R : Type u} [CommRing R]
    (h : IsUniversallyCatenaryRing R) (M : Submonoid R) (R' : Type u) [CommRing R']
    [Algebra R R'] [IsLocalization M R'] :
    IsUniversallyCatenaryRing R' := by
  intro A _ _ hft
  let _ : Algebra R A := ((algebraMap R' A).comp (algebraMap R R')).toAlgebra
  have : IsScalarTower R R' A := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨B, hBft, hloc⟩ := exists_subalgebra_finiteType_isLocalization M R' A hft
  have hloc' := hloc
  exact isCatenaryOrder_of_isLocalization (M.map (algebraMap R B)) A (h B hBft)

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000132`).

See `IsUniversallyCatenaryRing.of_isLocalization`.  `MP_9`'s `Nontrivial (Localization S)` side
condition is not used. -/
@[dart_metaproperty]
theorem MP_9_P_132 : MP_9 P_132 := by
  dsimp [MP_9, P_132, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, huc.of_isLocalization S (Localization S)⟩

/-! ### Arbitrary corners -/

/-- **Universal catenarity passes to finite-type algebras**, immediately from the definition:
"finitely generated over a finitely generated algebra is finitely generated"
(`RingHom.FiniteType.comp`).  Stacks [00NP](https://stacks.math.columbia.edu/tag/00NP).

In particular it passes to *quotients* `R ⧸ I` (with no properness hypothesis on `I`), which is
the case `MP_7_P_132` needs. -/
theorem IsUniversallyCatenaryRing.of_finiteType {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] (h : IsUniversallyCatenaryRing R) (hft : Algebra.FiniteType R S) :
    IsUniversallyCatenaryRing S := by
  intro A _ _ hftA
  let _ : Algebra R A := ((algebraMap S A).comp (algebraMap R S)).toAlgebra
  have hcomp : ((algebraMap S A).comp (algebraMap R S)).FiniteType :=
    RingHom.FiniteType.comp (RingHom.finiteType_algebraMap.mpr hftA)
      (RingHom.finiteType_algebraMap.mpr hft)
  exact h A hcomp

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000132`).

`MP_8_P_132` above is vacuous (a full central idempotent is `1`); `MP_7` drops fullness, so `e = 0`
is allowed and the corner may be the zero ring.  `PROP_000132` holds vacuously there (every
finite-type algebra over the zero ring is the zero ring, whose `Spec` is empty), so the
`CornerZero.lean` refutation does not apply and the metaproperty has to be proved.

`PROP_000132` is `commutative_only`, so `P_132.left R` forces `R` commutative and the corner `eRe`
is the quotient `R ⧸ (1 - e)` (`Corner.commQuotientEquiv`,
`DartLean/Slop/Matrix/CornerCommQuotient.lean`).  A quotient is a finite-type algebra, so
`IsUniversallyCatenaryRing.of_finiteType` closes it — no properness hypothesis, hence the `e = 0`
case is included.  (This is exactly the `MP_15` route; unlike `PROP_000131`, universal catenarity
*is* stable under finite-type extensions — that is what it was invented for.) -/
@[dart_metaproperty]
theorem MP_7_P_132 : MP_7 P_132 :=
  MP_7_of_quotient_of_isMulCommutative P_132 (fun ⟨h, _⟩ ↦ h) (by
    intro R _ I h
    obtain ⟨hcomm, huc⟩ := h
    exact ⟨inferInstance, huc.of_finiteType (inferInstance : Algebra.FiniteType R (R ⧸ I))⟩)

/-! ### Finitely generated algebras -/

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000132`).

This is the *raison d'être* of `PROP_000132`: "universally catenary" is by definition "every
finite-type algebra is catenary", and a finite-type algebra over a finite-type algebra is a
finite-type algebra (`RingHom.FiniteType.comp` / `Algebra.FiniteType.trans`), so the condition is
tautologically inherited.  Stacks [00NP](https://stacks.math.columbia.edu/tag/00NP); Matsumura,
*Commutative Ring Theory*, §31.  See `IsUniversallyCatenaryRing.of_finiteType` above.

Contrast `PROP_000131` (plain catenary), for which this is famously **false** — see the note in
`DartLean/Slop/RingProperties/P_131/Meta.lean`. -/
@[dart_metaproperty]
theorem MP_15_P_132 : MP_15 P_132 := by
  dsimp [MP_15, P_132, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, huc.of_finiteType ‹_›⟩

/-! ### Quotients (`MP_4`) and subrings (`MP_3`) -/

/-- **Quotient rings.**  DART-unrecorded (`METAPROP_000004` has no record for `PROP_000132`).  (DART has no `metaproperties.yaml` for `PROP_000132` at all.)

`R ⧸ I` is a finite-type `R`-algebra (generated by the empty set), so this is the `MP_15` route
again: `IsUniversallyCatenaryRing.of_finiteType` above (Stacks
[00NP](https://stacks.math.columbia.edu/tag/00NP); Matsumura, *Commutative Ring Theory*, §31).
`MP_4`'s properness hypothesis `I ≠ ⊤` is not needed — the zero ring is universally catenary
(every finite-type algebra over it is the zero ring, whose `Spec` is empty).

`MP_4` states the quotient as the `RingCon` quotient `I.ringCon.Quotient` of a two-sided ideal;
`TwoSidedIdeal.ringConQuotientRingEquiv` identifies it with `R ⧸ I.asIdeal`.

Contrast `PROP_000131` (plain catenary), where `MP_4` is *also* true (DART records it, and
`MP_4_P_131` proves it) but for a different reason: there the quotient's spectrum is an order
embedding onto a closed subset of `Spec R`, whereas here the whole point is stability under
finite-type extensions. -/
@[dart_metaproperty]
theorem MP_4_P_132 : MP_4 P_132 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact (P_132 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, huc.of_finiteType (inferInstance : Algebra.FiniteType R (R ⧸ I.asIdeal))⟩

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000132`).

Universal catenarity quantifies over finitely generated algebras `B` over `A = ∏ᵢRᵢ`, and such a
`B` is *not* a product — but it inherits the idempotent structure that matters: the images
`fⱼ = algebraMap A B (Pi.single j 1)` form a complete orthogonal family of idempotents, and that
alone splits `Spec B` into mutually incomparable pieces
(`isCatenaryOrder_of_orthogonalIdempotents`, `DartLean/Slop/Dimension/CatenaryDisjointUnion.lean`).

The `j`-th piece is `Spec (B ⧸ (1 - fⱼ))`, and that quotient is a finitely generated `R j`-algebra:
`R j` is the localization of `A` away from `Pi.single j 1`
(`PiSpec.isLocalizationAway_eval`), whose image in `B ⧸ (1 - fⱼ)` is `1`, so
`IsLocalization.lift` factors `A → B ⧸ (1 - fⱼ)` through `R j`, and finite generation descends
along the tower (`Algebra.FiniteType.of_restrictScalars_finiteType`).  Universal catenarity of the
factor then applies directly. -/
@[dart_metaproperty]
theorem MP_5_P_132 : MP_5.{u} P_132 := by
  classical
  dsimp [MP_5, P_132, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  refine ⟨PiSpec.isMulCommutative_pi hcomm, ?_⟩
  intro B _ _ hft
  cases nonempty_fintype ι
  refine isCatenaryOrder_of_orthogonalIdempotents
    (fun j => algebraMap (∀ i, R i) B (PiSpec.idem R j)) (fun i => ?_) (fun i j hij => ?_) ?_
    (fun j => ?_)
  · change algebraMap (∀ i, R i) B (PiSpec.idem R i) * algebraMap (∀ i, R i) B (PiSpec.idem R i)
      = algebraMap (∀ i, R i) B (PiSpec.idem R i)
    rw [← map_mul, (PiSpec.idem_isIdempotentElem i).eq]
  · show algebraMap (∀ i, R i) B (PiSpec.idem R i) * algebraMap (∀ i, R i) B (PiSpec.idem R j) = 0
    rw [← map_mul, PiSpec.idem_mul_idem_of_ne hij, map_zero]
  · show (∑ i, algebraMap (∀ i, R i) B (PiSpec.idem R i)) = 1
    rw [← map_sum, PiSpec.sum_idem R, map_one]
  · set I : Ideal B := Ideal.span {(1 : B) - algebraMap (∀ i, R i) B (PiSpec.idem R j)} with hI
    let := PiSpec.algEval R j
    have := PiSpec.isLocalizationAway_eval R j
    have : Algebra.FiniteType (∀ i, R i) (B ⧸ I) :=
      Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ (∀ i, R i) I)
        Ideal.Quotient.mk_surjective
    have hfj : (Ideal.Quotient.mk I) (algebraMap (∀ i, R i) B (PiSpec.idem R j)) = 1 := by
      have hmem : (1 : B) - algebraMap (∀ i, R i) B (PiSpec.idem R j) ∈ I := by
        rw [hI]; exact Ideal.mem_span_singleton_self _
      have h0 := (Ideal.Quotient.eq_zero_iff_mem (I := I)).2 hmem
      rw [map_sub, map_one, sub_eq_zero] at h0
      exact h0.symm
    have hone : algebraMap (∀ i, R i) (B ⧸ I) (PiSpec.idem R j) = 1 := by
      rw [IsScalarTower.algebraMap_apply (∀ i, R i) B (B ⧸ I)]
      exact hfj
    have hunits : ∀ y : Submonoid.powers (PiSpec.idem R j),
        IsUnit (algebraMap (∀ i, R i) (B ⧸ I) (y : ∀ i, R i)) := by
      rintro ⟨_, n, rfl⟩
      rw [map_pow, hone, one_pow]
      exact isUnit_one
    let : Algebra (R j) (B ⧸ I) :=
      (IsLocalization.lift (M := Submonoid.powers (PiSpec.idem R j)) hunits).toAlgebra
    have : IsScalarTower (∀ i, R i) (R j) (B ⧸ I) :=
      IsScalarTower.of_algebraMap_eq fun x =>
        (IsLocalization.lift_eq (M := Submonoid.powers (PiSpec.idem R j)) hunits x).symm
    have : Algebra.FiniteType (R j) (B ⧸ I) :=
      Algebra.FiniteType.of_restrictScalars_finiteType (∀ i, R i) (R j) _
    exact h j (B ⧸ I) inferInstance

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000132`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000132` ("universally catenary") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_132.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence universally catenary), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **A field is universally catenary**: it is Noetherian and Cohen-Macaulay, so
`isUniversallyCatenaryRing_of_isCohenMacaulayRing` (Matsumura Thm 17.9) applies — every finitely
generated algebra over it is a quotient of a polynomial ring, again Cohen-Macaulay, hence
catenary. -/
theorem P_132_of_field (K : Type u) [Field K] : P_132.left K := by
  refine ⟨inferInstance, ?_⟩
  change IsUniversallyCatenaryRing K
  have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
  have : IsCohenMacaulayRing K := IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K
  exact isUniversallyCatenaryRing_of_isCohenMacaulayRing

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000132`).

Immediate from `MP_15_P_132`: `R[X]` is a finite-type `R`-algebra and "universally catenary"
*means* "every finite-type algebra is catenary", so the condition is inherited tautologically
(`IsUniversallyCatenaryRing.of_finiteType` above).  This is the classical statement that a
universally catenary ring stays universally catenary after adjoining an indeterminate — EGA IV
5.6.2; Stacks [00NM](https://stacks.math.columbia.edu/tag/00NM) *ff.*  No Noetherian hypothesis
is needed for the *ascent* here (`P_132`'s predicate does not bundle one).

Contrast `not_MP_12_P_131`: plain catenarity does **not** pass to `R[X]` — see the `P_131`
docstring. That difference is exactly why DART has both `PROP_000131` and `PROP_000132`. -/
@[dart_metaproperty]
theorem MP_12_P_132 : MP_12 P_132 :=
  MP_12_of_MP_15_of_isMulCommutative P_132 (fun ⟨h, _⟩ ↦ h) MP_15_P_132

/-! ### Power series rings (`MP_14`) — **TRUE for Noetherian `R`, REFUTED as literally stated**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000132`),
**refuted without the Noetherian hypothesis**.  **No Lean theorem is claimed.**

**`MP_14 P_132` is false as literally stated (no Noetherian conjunct).**  Take `V` a rank-one
**non-discrete** valuation domain (value group `ℚ`).

* `V` is universally catenary in this repo's sense.  It is a Prüfer domain of finite Krull
  dimension, hence universally catenarian in the classical sense — A. Bouvier, D. E. Dobbs &
  M. Fontana, *Universally catenarian integral domains*, Adv. Math. **72** (1988) 211–238 (a
  locally finite-dimensional Prüfer domain is universally catenarian, and `dim V[x₁,…,xₙ] = n + 1`
  since Prüfer domains are stably strong `S`-domains).  Finite Krull dimension also supplies
  `IsCatenaryOrder`'s *existence* conjunct for free: in a finite-dimensional ring, a chain of
  maximal length between two comparable primes is automatically saturated.
* `V⟦X⟧` is not catenary: `𝔪` is not an SFT ideal, so `dim V⟦X⟧ = ∞` by Arnold (Trans. AMS
  **177** (1973) 299–304; uncountable, by Kang–Park, J. Algebra **388** (2013)), and `V⟦X⟧` is a
  local domain, which a catenary ring cannot be unless its dimension is finite.  Full argument and
  the finite-dimension lemma: `not_MP_14_P_131` in
  `DartLean/Slop/RingProperties/P_131/MetaRefutations.lean`.

A second, independent witness is `R = ∏_ℕ 𝔽₂` (universally catenary: von Neumann regular),
whose power series ring is `∏_ℕ 𝔽₂⟦X⟧` by `piPowerSeriesRingEquiv`
(`DartLean/Slop/Products/PiPowerSeries.lean`) — a product of DVRs, refuted by `not_MP_6_P_131`.

So the entry below is exactly right about the Noetherian hypothesis being load-bearing: it is not
just that no proof is available without it, the statement is **false** without it.

**For a Noetherian ring `R`, `R` universally catenary `⟹` `R⟦X⟧` universally catenary**: this is
the Nagata–Ratliff theorem — L. J. Ratliff, Jr., *On quasi-unmixed local domains, the altitude
formula, and the chain condition for prime ideals. I*, Amer. Math. J. **91** (1969) 508–528,
**Thm 3.1** — recorded as the `PSEP` entry for universal catenarity in the Kurano–Shimomoto table
below.  It is one of the two halves of `MP_14 P_136` (excellent), the other being Gabber's
quasi-excellence lifting theorem.

**Hypothesis flag.**  Classically "universally catenary" includes
Noetherian, and Ratliff's theorem is stated for Noetherian rings; `P_132`'s predicate
(`IsUniversallyCatenaryRing`, `P_132/Def.lean`) deliberately does **not** bundle
`IsNoetherianRing`, exactly as `P_134` does not.  So `MP_14 P_132` *as this repo literally states
it* is **not** covered by the literature — for non-Noetherian `R`, `R⟦X⟧` need not even be
Noetherian and the chain-condition argument has no starting point.  `MP_14 (P_132 ∧ P_64)` is
what Ratliff gives.  (Compare `MP_12_P_132` below, which needs no Noetherian hypothesis because it
goes through `MP_15` and finite-type algebras.)

**Not formalized**: Ratliff's theorem is a genuine dimension-theory development (the altitude
formula, quasi-unmixedness) with nothing in Mathlib to build on.

**The reference table.**  K. Kurano & K. Shimomoto, *Ideal-adic completion of quasi-excellent
rings (after Gabber)*, arXiv:1609.09246v2 (2019), **Appendix A (p. 15)**,
tabulates exactly this question for the whole family.  Their **`PSEP`** ("power series extension
property": *for any Noetherian `A`, `A` is `P` `⟹` `A[[x]]` is `P`*) **is literally `MP_14`
restricted to Noetherian rings**, and the table reads:

| `P` | LLP | LP | **PSEP** | ICP |
|---|---|---|---|---|
| G-ring (`P_133`) | ✓ | ✗ | **✗** | ✗ |
| quasi-excellent (`P_135`) | ✓ | ✓ | **✓** | ✓ |
| excellent (`P_136`) | ✗ | ✗ | **✓** | ✓ |
| universally catenary (`P_132`) | ✗ | ✗ | **✓** | ✓ |
| Nagata (`P_140`) | ✓ | ✓ | **✓** | ✓ |

with attributions: PSEP for quasi-excellent = **Gabber** (their Main Theorem 1/2, via weak local
uniformization, Illusie–Laszlo–Orgogozo, Astérisque 363–364; the characteristic-0 case is
Nishimura–Nishimura 1987); PSEP for universally catenary = **Nagata–Ratliff** (Ratliff, *Amer. J.
Math.* **91** (1969) 508–528, Thm 3.1); PSEP for Nagata = **Marot 1975** (J. Marot, *Sur les anneaux universellement japonais* (1975),
Prop. 3.5); the ✗ for G-ring = **Nishimura**, *Ideal-adic completion of Noetherian rings*, J. Math.
Kyoto Univ. **21** (1981) 153–169.  (Their `LP ⟹ PSEP` is immediate; `ICP ⟺ PSEP` holds for every
`P` here because all six classes are closed under both polynomial extension and homomorphic
images, and `A[[x]]` *is* the `(x)`-adic completion of `A[x]`.)
 -/

/-- **`MP_11` ("is local") is TRUE for `P_132` (universally catenary).**  DART-unrecorded.  For a
finite-type `R`-algebra `A` and a prime `Q ⊆ A` over `𝔭`, `(R ∖ 𝔭)⁻¹A` is a finite-type
`R_𝔭`-algebra (hence catenary) whose `Spec` is an order-convex set of primes of `A` containing
`Iic Q` (`isUniversallyCatenaryRing_of_localization_atPrime`, `DartLean/Slop/Dimension/CatenaryLocal.lean`).
No Noetherian hypothesis is needed, matching this repo's `IsUniversallyCatenaryRing`. -/
@[dart_metaproperty]
theorem MP_11_P_132 : MP_11 P_132 := by
  dsimp only [MP_11]
  intro R _ _ H
  refine ⟨⟨⟨mul_comm⟩⟩, isUniversallyCatenaryRing_of_localization_atPrime fun 𝔭 h𝔭 => ?_⟩
  obtain ⟨_, huc⟩ := @H 𝔭 h𝔭
  exact huc

end DartLean
