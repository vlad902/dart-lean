module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_135.Def
public import DartLean.Slop.RingProperties.P_133.Meta
public import DartLean.Slop.RingProperties.P_134.Meta

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_135` ("quasi-excellent")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center), `METAPROP_000008` (full corners) or `METAPROP_000009`
(localizations) for `PROP_000135`; the declarations below are findings,
*suggestions* for DART rather than
corrections of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000135`).

`PROP_000135` ("quasi-excellent") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_135.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_135 : MP_10 P_135 := MP_10_of_isMulCommutative P_135 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000135`).

`PROP_000135` ("quasi-excellent") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_135.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_135 : MP_8 P_135 := MP_8_of_isMulCommutative P_135 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000135`).

`PROP_000135` is *defined* in DART as "Grothendieck and J-2", and `P_135` formalizes it as exactly
that conjunction, so this is the conjunction of `MP_9_P_133` (`IsGrothendieckRing.of_isLocalization`,
Stacks [07PV](https://stacks.math.columbia.edu/tag/07PV) machinery) and `MP_9_P_134`
(`IsJ2.of_isLocalization`).  The classical statement — a localization of a quasi-excellent ring is
quasi-excellent — is EGA IV 7.8.3 (i); Matsumura, *Commutative Ring Theory*, §32.

DART already records `METAPROP_000009` true for `PROP_000133`, so the only genuinely new input is
the J-2 half. -/
@[dart_metaproperty]
theorem MP_9_P_135 : MP_9 P_135 := by
  dsimp [MP_9, P_135, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, hG, hJ⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨inferInstance, hG.of_isLocalization S (Localization S),
    hJ.of_isLocalization S (Localization S)⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000135`).

`MP_8_P_135` is vacuous (a full central idempotent is `1`); `MP_7` drops fullness, so `e = 0` is
allowed and the corner may be the zero ring — on which `PROP_000135` holds vacuously, so the
`CornerZero.lean` refutation does not apply and there is real content.

`PROP_000135` is `commutative_only`, so the corner `eRe` of a ring with the property is the
quotient `R ⧸ (1 - e)` (`Corner.commQuotientEquiv`, `DartLean/Slop/Matrix/CornerCommQuotient.lean`), and
a quotient is a finite-type algebra.  Both conjuncts are stable under finite-type extensions:
`IsGrothendieckRing.of_finiteType` (`DartLean/Slop/Excellence/UniversallyJapanese.lean`; Stacks
[07PS](https://stacks.math.columbia.edu/tag/07PS), a finite-type algebra over a G-ring is a
G-ring) and `IsJ2.of_finiteType` (`P_134/Meta.lean`).  Classically: quasi-excellence is stable
under finite-type extensions, EGA IV 7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32. -/
@[dart_metaproperty]
theorem MP_7_P_135 : MP_7 P_135 :=
  MP_7_of_quotient_of_isMulCommutative P_135 (fun ⟨h, _⟩ ↦ h) (by
    intro R _ I h
    obtain ⟨hcomm, hG, hJ⟩ := h
    have hft : Algebra.FiniteType R (R ⧸ I) := inferInstance
    exact ⟨inferInstance, hG.of_finiteType hft, hJ.of_finiteType hft⟩)

/-! ### Finitely generated algebras -/

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000135`).

Conjunct by conjunct: `IsGrothendieckRing.of_finiteType` (Grothendieck's theorem, Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) — this is `MP_15_P_133`, which DART *does*
record as `true`) and `IsJ2.of_finiteType` (`MP_15_P_134`, tautological in the definition of J-2).
Classically: a finite-type algebra over a quasi-excellent ring is quasi-excellent, EGA IV
7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32. -/
@[dart_metaproperty]
theorem MP_15_P_135 : MP_15 P_135 := by
  dsimp [MP_15, P_135, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, hG, hJ⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hft : Algebra.FiniteType R A := ‹_›
  exact ⟨inferInstance, hG.of_finiteType hft, hJ.of_finiteType hft⟩

/-! ### Quotients (`MP_4`) -/

/-- **Quotient rings — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000135`).

Free from the two conjuncts of `Def.lean` (`P_133 ∧ P_134`), both of which have `MP_4`:
`MP_4_P_133` (`IsGrothendieckRing.quotient`, Stacks
[07PP](https://stacks.math.columbia.edu/tag/07PP)(3)) and `MP_4_P_134`
(`IsJ2.of_finiteType`, tautological in the definition of J-2).  Both are instances of the same
fact — `R ⧸ I` is a finite-type `R`-algebra and quasi-excellence is stable under finite-type
extensions (EGA IV 7.8.3 (ii); Matsumura, *Commutative Ring Theory*, §32) — so this is literally
the proof of `MP_7_P_135` with `Corner.commQuotientEquiv` replaced by
`TwoSidedIdeal.ringConQuotientRingEquiv`.

`MP_4`'s properness hypothesis `I ≠ ⊤` is not needed: the zero ring is quasi-excellent
(Noetherian, and `Spec` empty). -/
@[dart_metaproperty]
theorem MP_4_P_135 : MP_4 P_135 := by
  dsimp [MP_4, RingProperty.left]
  intro R _ I _ h
  obtain ⟨hcomm, hG, hJ⟩ := h
  let _ : CommRing R := IsMulCommutative.instCommRing
  have hft : Algebra.FiniteType R (R ⧸ I.asIdeal) := inferInstance
  exact (P_135 : RingProperty).well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
    ⟨inferInstance, hG.of_finiteType hft, hJ.of_finiteType hft⟩

/-! ## Products (`MP_5`/`MP_6`) -/

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000135`).

Quasi-excellence is `P_133 ∧ P_134` on the nose (`Def.lean`), so this is the conjunction of
`MP_5_P_133` (Grothendieck: stalk-local plus the `Pi` Noetherian instance) and `MP_5_P_134` (J-2:
the idempotent splitting of `Spec` of a finitely generated algebra).  No new mathematics. -/
@[dart_metaproperty]
theorem MP_5_P_135 : MP_5.{u} P_135 := by
  have h133 : MP_5.{u} P_133 := MP_5_P_133
  have h134 : MP_5.{u} P_134 := MP_5_P_134
  dsimp [MP_5, P_133, P_134, P_135, RingProperty.left] at h133 h134 ⊢
  intro ι _ _ R _ h
  choose hcomm hG hJ using h
  exact ⟨(h133 R fun i => ⟨hcomm i, hG i⟩).1, (h133 R fun i => ⟨hcomm i, hG i⟩).2,
    (h134 R fun i => ⟨hcomm i, hJ i⟩).2⟩

/-- **A field is quasi-excellent**: Grothendieck by `P_133_of_field`, J-2 by `P_134_of_field`. -/
theorem P_135_of_field (K : Type u) [Field K] : P_135.left K :=
  ⟨inferInstance, (P_133_of_field K).2, (P_134_of_field K).2⟩

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000135`).

Immediate from `MP_15_P_135`: `R[X]` is a finite-type `R`-algebra, and both conjuncts of
quasi-excellence ascend along a finite-type ring map — the G-ring half by Stacks
[07PV](https://stacks.math.columbia.edu/tag/07PV) (`IsGrothendieckRing.of_finiteType`), the J-2
half tautologically (`IsJ2.of_finiteType`, Stacks
[07P7](https://stacks.math.columbia.edu/tag/07P7)).  This is EGA IV 7.8.3(ii)/(iii): quasi-
excellence is stable under passage to a finitely generated algebra, `R[X]` in particular. -/
@[dart_metaproperty]
theorem MP_12_P_135 : MP_12 P_135 :=
  MP_12_of_MP_15_of_isMulCommutative P_135 (fun ⟨h, _⟩ ↦ h) MP_15_P_135

/-! ### Power series rings (`MP_14`) — **mathematically TRUE, formalization out of reach**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000135`),
settled via Valabrega (1975).  **No Lean theorem is claimed.**

**`MP_14 P_135` is true**: for a Noetherian ring `A`, if `A` is quasi-excellent then so is
`A[[x₁,…,xₙ]]`.  This is Gabber's theorem on the *lifting problem*
(Grothendieck, EGA IV Remarque (7.4.8)):

> **Main Theorem 1 (Nishimura–Nishimura; Gabber).**  Let `A` be Noetherian, `I ⊆ A` an ideal, and
> suppose `A` is `I`-adically complete.  If `A/I` is quasi-excellent, so is `A`.

Apply it with `A = R⟦X⟧` and `I = (X)`: `R⟦X⟧` is Noetherian (Hilbert basis for power series) and
`(X)`-adically complete, with `R⟦X⟧/(X) ≅ R`.  Kurano–Shimomoto state the consequence explicitly
as their Main Theorem 2.  `P_135`'s `IsGrothendieckRing` conjunct bundles `IsNoetherianRing`, so
the Noetherian hypothesis is already carried by the predicate.

**Why it is not formalized, and will not be.**  Gabber's proof runs through his weak local
uniformization theorem for quasi-excellent schemes (alteration coverings; Illusie–Laszlo–Orgogozo,
Astérisque **363–364**), plus the Brodmann–Rotthaus theorem on the regular locus.  Nothing in that
chain exists in Mathlib, and none of it is a reasonable formalization target.

**What Valabrega actually gives, for the record** (the paper requested for this wall): P. Valabrega, *On the excellent property for power series rings over
polynomial rings*, J. Math. Kyoto Univ. **15-2** (1975) 387–395, proves only the **base-specific**
statement — `k[X₁,…,Xₙ][[Y₁,…,Y_m]]` is J-2 (Thm 2), a G-ring (Thm 3) and excellent (Thm 4) for an
arbitrary field `k`, plus Cor. 5 (the `𝔞`-adic completion of a finite-type `k`-algebra is
excellent) and Thm 6 (restricted power series over an equicharacteristic complete local ring).  It
never states the general ascent, which was open in 1975 and was settled only by Gabber.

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

`MP_13 P_135` is true: the `I`-adic completion of a quasi-excellent ring is quasi-excellent,
K. Kurano & K. Shimomoto, *Ideal-adic completion of quasi-excellent rings (after Gabber)*,
Kyoto J. Math. **61** (2021), no. 3, 707–722 (arXiv:1609.09246), Main Theorem 2 (from Main Theorem 1 = Gabber's lifting theorem, via weak local
uniformization).  `P_135`'s G-ring conjunct supplies the Noetherian hypothesis.  Proving it in Lean
would also give `MP_14_P_135` (`MP_14_of_MP_12_of_MP_13`).  Not formalizable here. -/

end DartLean
