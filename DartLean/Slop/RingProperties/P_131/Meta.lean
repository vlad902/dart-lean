module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_131.Def
public import DartLean.Slop.Dimension.CatenaryDisjointUnion
public import DartLean.Slop.Framework.QuotientCorrespondence
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Matrix.CornerCommQuotient
public import DartLean.Slop.Dimension.CatenaryLocal
public import MathlibPRs.PR29533.RingTheory.CohenMacaulay.Maximal

@[expose] public section

universe u

namespace DartLean

@[dart_metaproperty]
theorem MP_4_P_131 : MP_4 P_131 := by
  dsimp [MP_4, P_131, SymmetricRingProperty.ofCommRingProperty, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, hcat⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hcommQ : IsMulCommutative I.ringCon.Quotient :=
    I.ringCon.mk'_surjective.isMulCommutative
  refine ⟨hcommQ, ?_⟩
  let _ : CommRing I.ringCon.Quotient := IsMulCommutative.instCommRing
  have hquot := isCatenaryOrder_quotient I.asIdeal hcat
  exact IsCatenaryOrder.of_orderIso (PrimeSpectrum.comapEquiv (TwoSidedIdeal.ringConQuotientRingEquiv I).symm) hquot

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000131`).

`PROP_000131` ("catenary") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_131.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_131 : MP_10 P_131 := MP_10_of_isMulCommutative P_131 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000131`).

`PROP_000131` ("catenary") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_131.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_131 : MP_8 P_131 := MP_8_of_isMulCommutative P_131 fun ⟨h, _⟩ ↦ h

/-! ### Localizations -/

/-- **Catenarity passes to localizations.**  Stacks
[00NM](https://stacks.math.columbia.edu/tag/00NM) (a localization of a catenary ring is
catenary); Matsumura, *Commutative Ring Theory*, §31.

The primes of `M⁻¹R` correspond order-isomorphically to the primes of `R` disjoint from `M`
(`IsLocalization.primeSpectrumOrderIso`).  That subset of `Spec R` is *downward closed* — a prime
contained in one disjoint from `M` is again disjoint from `M` — hence order-convex, so
`IsCatenaryOrder.subtype` (`DartLean/Slop/Dimension/Catenary.lean`) applies directly.

This is the localization half of the "catenary descends to a downward-closed subposet of `Spec`"
principle; `isCatenaryOrder_quotient` is the (upward-closed) quotient half. -/
theorem isCatenaryOrder_of_isLocalization {R : Type u} [CommRing R] (M : Submonoid R)
    (A : Type u) [CommRing A] [Algebra R A] [IsLocalization M A]
    (h : IsCatenaryOrder (PrimeSpectrum R)) : IsCatenaryOrder (PrimeSpectrum A) := by
  refine IsCatenaryOrder.of_orderIso (IsLocalization.primeSpectrumOrderIso M A).symm ?_
  refine IsCatenaryOrder.subtype
    (s := {p : PrimeSpectrum R | Disjoint (M : Set R) (p.asIdeal : Set R)}) ?_ h
  refine ⟨fun x hx y hy z hz => ?_⟩
  exact Set.disjoint_of_subset_right hz.2 hy

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000131`).

"A localization of a catenary ring is catenary" — Stacks
[00NM](https://stacks.math.columbia.edu/tag/00NM).  See `isCatenaryOrder_of_isLocalization`.
`MP_9`'s `Nontrivial (Localization S)` side condition is not used (`Spec` of the zero ring is
empty, and `IsCatenaryOrder` is vacuous there). -/
@[dart_metaproperty]
theorem MP_9_P_131 : MP_9 P_131 := by
  dsimp [MP_9, P_131, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hcat⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, isCatenaryOrder_of_isLocalization S (Localization S) hcat⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000131`).

`MP_7` drops `MP_8`'s fullness hypothesis, so the vacuity shortcut behind `MP_8_P_131` is
unavailable: `e = 0` is a legal idempotent and `0·R·0` is the zero ring.  `PROP_000131` survives
that degenerate case (`Spec` of the zero ring is empty, so `IsCatenaryOrder` is vacuous), so there
is genuine content, and the content is `MP_4`.

Indeed `PROP_000131` is `commutative_only`, so `P_131.left R` forces `R` commutative, every
idempotent is central, and the corner `eRe` is literally the quotient `R ⧸ (1 - e)` — see
`Corner.commQuotientEquiv` in `DartLean/Slop/Matrix/CornerCommQuotient.lean`.  So this is `MP_4_P_131`
(`isCatenaryOrder_quotient`, Stacks [00NL](https://stacks.math.columbia.edu/tag/00NL)) applied to
the principal ideal generated by the complementary idempotent, and — crucially —
`isCatenaryOrder_quotient` carries *no* properness hypothesis, so `Ideal.span {1 - 0} = ⊤` (the
`e = 0` case) is covered too.

Note this is **not** obtainable from `MP_15`: catenarity notoriously fails to pass to finite-type
algebras (that failure is the whole reason `PROP_000132`, universally catenary, exists). -/
@[dart_metaproperty]
theorem MP_7_P_131 : MP_7 P_131 :=
  MP_7_of_quotient_of_isMulCommutative P_131 (fun ⟨h, _⟩ ↦ h) (by
    intro R _ I h
    obtain ⟨hcomm, hcat⟩ := h
    exact ⟨inferInstance, isCatenaryOrder_quotient I hcat⟩)

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000131`).

`P_131` is a purely order-theoretic condition on `PrimeSpectrum R`, and for a finite product
`Spec (∏ᵢRᵢ)` is the disjoint union of the `Spec (Rᵢ)`: every prime misses exactly one coordinate
idempotent `Pi.single j 1`, primes coming from different coordinates are incomparable, and each
component is order-isomorphic to `Spec (R j)`.  Chains therefore never cross components, so both
clauses of `IsCatenaryOrder` (existence of a saturated chain between comparable elements, and
equality of the lengths of all such chains) are checked one component at a time.

Machinery: `PiSpec.isCatenaryOrder_pi` / `IsCatenaryOrder.of_cover`
(`DartLean/Slop/Dimension/CatenaryDisjointUnion.lean`). -/
@[dart_metaproperty]
theorem MP_5_P_131 : MP_5.{u} P_131 := by
  classical
  dsimp [MP_5, P_131, RingProperty.left]
  intro ι _ _ R _ h
  choose hcomm h using h
  let : ∀ i, CommRing (R i) := fun i => @IsMulCommutative.instCommRing (R i) _ (hcomm i)
  exact ⟨PiSpec.isMulCommutative_pi hcomm, PiSpec.isCatenaryOrder_pi R h⟩

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000131`).  Both are **false**, for the single reason that kills every `commutative_only`
DART property at once.

`PROP_000131` ("catenary") is `commutative_only: true` in DART and is built here via `SymmetricRingProperty.ofCommRingProperty`,
so `P_131.left R` forces `IsMulCommutative R`.  The witness is `QWitness.{u}` (`ULift ℚ`, a field hence Noetherian Cohen-Macaulay hence catenary), which is nontrivial; but
`Matrix (Fin 2) (Fin 2) QWitness.{u}` is **never** commutative (`not_isMulCommutative_matrix_two`: the
matrix units satisfy `E₁₂ * E₂₁ = E₁₁ ≠ E₂₂ = E₂₁ * E₁₂`).  `MP_2` would have to produce that
ring at `n = 2`, and `MP_1` would too, since `IsMoritaEquivalent.matrix` makes `R` Morita
equivalent to `Matrix (Fin 2) (Fin 2) R`.  Generic argument in
`DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`.

Independent cross-check against the literature: a Morita-invariant or matrix-stable property is
by definition insensitive to passing to `Mₙ(R)`, and no property whose defining condition includes
commutativity can be (Lam, *Lectures on Modules and Rings*, §18: commutativity is the standard
example of a **non**-Morita-invariant property). -/

/-- **A field is catenary**: it is Noetherian and Cohen-Macaulay (a field is a regular local ring),
so `isCatenaryOrder_of_isCohenMacaulayRing` (Matsumura Thm 17.4(ii)) applies.  Concretely
`PrimeSpectrum K` is a single point and the only saturated chains are the trivial ones. -/
theorem P_131_of_field (K : Type u) [Field K] : P_131.left K := by
  refine ⟨inferInstance, ?_⟩
  change IsCatenaryOrder (PrimeSpectrum K)
  have : IsCohenMacaulayLocalRing K := isCohenMacaulayLocalRing_of_isRegularLocalRing
  have : IsCohenMacaulayRing K := IsCohenMacaulayRing.of_isCohenMacaulayLocalRing K
  exact isCatenaryOrder_of_isCohenMacaulayRing

/-! ## Finitely generated algebras (`MP_15`) — **REFUTED**

**`MP_15 P_131` is false.**  DART-unrecorded (`METAPROP_000015` has no record for `PROP_000131`).  No theorem is stated here; this note records the refutation.

*The argument is definitional, not an argument at all.*  Unfolding both sides,

  `MP_15 P_131  ↔  ∀ R comm., IsCatenaryOrder (PrimeSpectrum R) →
                     ∀ A comm. with `Algebra.FiniteType R A`, IsCatenaryOrder (PrimeSpectrum A)`
             `↔  ∀ R comm., P_131 R → P_132 R`,

since `IsUniversallyCatenaryRing` (`DartLean/Slop/RingProperties/P_132/Def.lean`) *is* the inner
quantifier.  So `MP_15 P_131` says exactly **"catenary `⟹` universally catenary"**, and any ring
separating `PROP_000131` from `PROP_000132` refutes it.  This is strictly cheaper than the `MP_12`
route `not_MP_12_P_131` (which had to iterate `MP_12` and then apply `MP_4_P_131`): here no
iteration and no quotient step is needed, the two properties are matched by definition.

**Witness: DART's own `RING_000135`** ("catenary, not universally catenary": `PROP_000131` true,
`PROP_000132` false, `CITE_000521` = Stacks
[02JE](https://stacks.math.columbia.edu/tag/02JE)).  Classically this is Nagata's `2`-dimensional
Noetherian local domain — Nagata, *Local Rings* (1962), Appendix, Example 2; Stacks 02JE presents
the simplest case and derives the failure from the dimension formula, which would force
`dim(B_{𝔪B}) = 2` if `A` were universally catenary.  (A `2`-dimensional Noetherian local domain is
automatically catenary, which is what makes the example so economical.)  Ogoma,
*Non-catenary pseudo-geometric normal rings*, Japan. J. Math. **6** (1980) 147–163, gives the
normal variant.

**Formalized:** `not_MP_15_P_131` (`P_131/MetaRefutations.lean`), from
`not_MP_12_P_131` via `MP_12_of_MP_15_of_isMulCommutative`.

*No non-Noetherian shortcut is available here*, unlike the neighbouring J-1 column.  The cheap
`MP_15` refuters do not apply: `MP_4_P_131` (quotients) and `MP_9_P_131` (localizations) are both
**true**, so the counterexample must be a genuine polynomial extension, and every elementary
non-Noetherian candidate considered stays catenary — a rank-`1` valuation domain `V` is
catenary and `V[X]` is again catenary (`V` is Prüfer, hence a stably strong `S`-domain); a Boolean
ring `B` has an antichain `Spec`, and `B[X]` is a fibrewise `𝔽₂[X]`, hence catenary; and the
`MP_11`-style fibre-product witnesses have `Spec` a disjoint union of copies of `Spec k` and
`Spec k[x]`, which survives `⊗ k[X]`.  The plausible non-Noetherian route — a `1`-dimensional
domain that is not a strong `S`-domain, so that `ht(𝔪R[X]) = 2 > 1 = ht 𝔪` (Seidenberg's
`dim R[X] = 3` examples; Malik–Mott, *Strong S-domains*, J. Pure Appl. Algebra **28** (1983)
249–264) — was not pushed to a complete verification that `R[X]` fails `IsCatenaryOrder`, and is
not needed given `RING_000135`. -/

/-- **`MP_11` ("is local") is TRUE for `P_131` (catenary).**  DART-unrecorded.  Saturated chains
ending at `𝔮` live in `Iic 𝔮 ≃o Spec R_𝔮`, so catenarity of every stalk gives catenarity of `R`
(`isCatenaryOrder_of_localization_atPrime`, `DartLean/Slop/Dimension/CatenaryLocal.lean`). -/
@[dart_metaproperty]
theorem MP_11_P_131 : MP_11 P_131 := by
  dsimp only [MP_11]
  intro R _ _ H
  refine ⟨⟨⟨mul_comm⟩⟩, isCatenaryOrder_of_localization_atPrime fun 𝔭 h𝔭 => ?_⟩
  obtain ⟨_, hcat⟩ := @H 𝔭 h𝔭
  exact hcat

end DartLean
