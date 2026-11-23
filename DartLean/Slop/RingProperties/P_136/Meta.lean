module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_136.Def
public import DartLean.Slop.RingProperties.P_132.Meta
public import DartLean.Slop.RingProperties.P_133.Meta
public import DartLean.Slop.RingProperties.P_134.Meta

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_136` ("excellent")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center), `METAPROP_000008` (full corners) or `METAPROP_000009`
(localizations) for `PROP_000136`; the declarations below are findings,
*suggestions* for DART rather than
corrections of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000136`).

`PROP_000136` ("excellent") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_136.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_136 : MP_10 P_136 := MP_10_of_isMulCommutative P_136 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000136`).

`PROP_000136` ("excellent") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_136.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_136 : MP_8 P_136 := MP_8_of_isMulCommutative P_136 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000136`).

`PROP_000136` is *defined* in DART as "quasi-excellent and universally catenary", and `P_136`
formalizes it as exactly that conjunction, so this is `MP_9_P_135` (itself
`MP_9_P_133 ∧ MP_9_P_134`) together with `MP_9_P_132`
(`IsUniversallyCatenaryRing.of_isLocalization`).  The classical statement — a localization of an
excellent ring is excellent — is EGA IV 7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32,
Theorem 32.2. -/
@[dart_metaproperty]
theorem MP_9_P_136 : MP_9 P_136 := by
  dsimp [MP_9, P_136, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, ⟨hG, hJ⟩, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, ⟨hG.of_isLocalization S (Localization S),
    hJ.of_isLocalization S (Localization S)⟩, huc.of_isLocalization S (Localization S)⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000136`).

`MP_8_P_136` is vacuous (a full central idempotent is `1`); `MP_7` allows `e = 0`, whose corner is
the zero ring, on which `PROP_000136` holds vacuously — so the `CornerZero.lean` refutation does
not apply and the metaproperty has real content.

`PROP_000136` is `commutative_only`, so the corner `eRe` is the quotient `R ⧸ (1 - e)`
(`Corner.commQuotientEquiv`, `DartLean/Slop/Matrix/CornerCommQuotient.lean`), a finite-type `R`-algebra;
all three conjuncts are stable under finite-type extensions
(`IsGrothendieckRing.of_finiteType`, `IsJ2.of_finiteType`,
`IsUniversallyCatenaryRing.of_finiteType`), so `MP_7_P_136` is the conjunction of `MP_7_P_135` and
`MP_7_P_132`'s content.  Classically: a finite-type algebra over an excellent ring is excellent,
EGA IV 7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32, Theorem 32.2. -/
@[dart_metaproperty]
theorem MP_7_P_136 : MP_7 P_136 :=
  MP_7_of_quotient_of_isMulCommutative P_136 (fun ⟨h, _⟩ ↦ h) (by
    intro R _ I h
    obtain ⟨hcomm, ⟨hG, hJ⟩, huc⟩ := h
    have hft : Algebra.FiniteType R (R ⧸ I) := inferInstance
    exact ⟨inferInstance, ⟨hG.of_finiteType hft, hJ.of_finiteType hft⟩, huc.of_finiteType hft⟩)

/-! ### Finitely generated algebras -/

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000136`).

The classical statement "a finite-type algebra over an excellent ring is excellent" — EGA IV
7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32, Theorem 32.2.  Conjunct by conjunct it is
`IsGrothendieckRing.of_finiteType` (`MP_15_P_133`), `IsJ2.of_finiteType` (`MP_15_P_134`) and
`IsUniversallyCatenaryRing.of_finiteType` (`MP_15_P_132`); the last two are tautological, only the
G-ring half has content. -/
@[dart_metaproperty]
theorem MP_15_P_136 : MP_15 P_136 := by
  dsimp [MP_15, P_136, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, ⟨hG, hJ⟩, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hft : Algebra.FiniteType R A := ‹_›
  exact ⟨inferInstance, ⟨hG.of_finiteType hft, hJ.of_finiteType hft⟩, huc.of_finiteType hft⟩

/-! ### Quotients (`MP_4`) -/

/-- **Quotient rings — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000136`).

Conjunct by conjunct, all three already available: `MP_4_P_133` (`IsGrothendieckRing.quotient`),
`MP_4_P_134` (`IsJ2.of_finiteType`) and `MP_4_P_132`
(`IsUniversallyCatenaryRing.of_finiteType`) — a quotient `R ⧸ I` is a finite-type `R`-algebra and
excellence is stable under finite-type extensions (EGA IV 7.8.3 (ii); Matsumura, *Commutative Ring
Theory*, §32, Theorem 32.2).  Same proof as `MP_7_P_136`, with the corner equivalence replaced by
`TwoSidedIdeal.ringConQuotientRingEquiv`; the properness hypothesis `I ≠ ⊤` is not used. -/
@[dart_metaproperty]
theorem MP_4_P_136 : MP_4 P_136 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ h
  obtain ⟨hcomm, ⟨hG, hJ⟩, huc⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hft : Algebra.FiniteType R (R ⧸ I.asIdeal) := inferInstance
  exact (P_136 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, ⟨hG.of_finiteType hft, hJ.of_finiteType hft⟩, huc.of_finiteType hft⟩

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000136`).

Excellence is `P_133 ∧ P_134 ∧ P_132` on the nose (`Def.lean`, and `T_357`), so this is a
three-way conjunction of already-proved facts: `MP_5_P_133` (Grothendieck), `MP_5_P_134` (J-2) and
`MP_5_P_132` (universally catenary).  All three rest on the same mechanism — every prime of a
*finite* product misses a coordinate idempotent, so `Spec` splits into finitely many clopen pieces
with matching stalks (`DartLean/Slop/Products/PiSpectrum.lean`, `CatenaryDisjointUnion.lean`,
`PrimeLocusIdempotentSplit.lean`).  No new mathematics here. -/
@[dart_metaproperty]
theorem MP_5_P_136 : MP_5.{u} P_136 := by
  have h133 : MP_5.{u} P_133 := MP_5_P_133
  have h134 : MP_5.{u} P_134 := MP_5_P_134
  have h132 : MP_5.{u} P_132 := MP_5_P_132
  dsimp [MP_5, P_132, P_133, P_134, P_136, RingProperty.left] at h132 h133 h134 ⊢
  intro ι _ _ R _ h
  choose hcomm hGJ huc using h
  exact ⟨(h133 R fun i => ⟨hcomm i, (hGJ i).1⟩).1,
    ⟨(h133 R fun i => ⟨hcomm i, (hGJ i).1⟩).2, (h134 R fun i => ⟨hcomm i, (hGJ i).2⟩).2⟩,
    (h132 R fun i => ⟨hcomm i, huc i⟩).2⟩

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000136`).

Immediate from `MP_15_P_136`: `R[X]` is a finite-type `R`-algebra, and all three conjuncts of
excellence ascend along a finite-type ring map (G-ring: Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV); J-2: Stacks
[07P7](https://stacks.math.columbia.edu/tag/07P7); universal catenarity: definitional).  This is
the classical "`R` excellent `⟹` `R[X]` excellent", EGA IV 7.8.3(ii); Stacks
[07QU](https://stacks.math.columbia.edu/tag/07QU).

The matching power-series question (`MP_14`) is a genuinely different and much harder statement —
see the module docstring. -/
@[dart_metaproperty]
theorem MP_12_P_136 : MP_12 P_136 :=
  MP_12_of_MP_15_of_isMulCommutative P_136 (fun ⟨h, _⟩ ↦ h) MP_15_P_136

/-! ### Power series rings (`MP_14`) — **mathematically TRUE, formalization out of reach**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000136`),
settled via Valabrega (1975).  **No Lean theorem is claimed.**

**`MP_14 P_136` is true**: for a Noetherian ring `A`, if `A` is excellent then so is
`A[[x₁,…,xₙ]]` — Kurano–Shimomoto, **Main Theorem 2** (after Gabber), stated there in exactly this
form.  It is the conjunction of the two conjuncts of `P_136` handled separately:

* the quasi-excellent half is Gabber's lifting theorem (see `P_135/Meta.lean`);
* the universally catenary half is the **Nagata–Ratliff** theorem (Ratliff, *Amer. J. Math.* **91**
  (1969) 508–528, Thm 3.1), i.e. `MP_14 P_132` (see `P_132/Meta.lean`).

`P_136`'s predicate bundles `IsGrothendieckRing`, hence `IsNoetherianRing`, so the Noetherian
hypothesis PSEP needs is already present — **no extra hypothesis** beyond what `P_136` states.

Note the sharp contrast with `MP_14 P_133` (G-ring), which is **false** (Nishimura 1981): dropping
the J-2 conjunct from quasi-excellence breaks the power-series ascent.  Also note the contrast in
the *other* direction with the semi-local lifting property, which fails for excellent and for
universally catenary (Greco, *Nagoya Math. J.* **87** (1982) 95–100) — the power-series statement
is genuinely easier than the general semi-local lifting statement.

**Valabrega 1975** (P. Valabrega, *On the excellent property for power series rings over polynomial rings* (1975)), the paper originally requested for this cell, proves
only `k[X][[Y]]` excellent (Thm 4) for a field `k`, not the general ascent — see
`P_135/Meta.lean` for detail.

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

/-! ### Adic completion (`MP_13`) — TRUE in the literature, not formalized (pass C)

`MP_13 P_136` is true: K. Kurano & K. Shimomoto, *Ideal-adic completion of quasi-excellent rings (after Gabber)*,
Kyoto J. Math. **61** (2021), no. 3, 707–722 (arXiv:1609.09246), Main Theorem 2 (quasi-excellent part: Gabber; universally catenary
part: Ratliff, *Amer. J. Math.* **91** (1969) 508–528, Thm 3.1, via PSEP ⟺ ICP).  Would also
give `MP_14 P_136`.  Not formalizable here. -/

end DartLean
