module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_140.Def
public import DartLean.Slop.RingProperties.P_139.Meta
public import DartLean.Slop.RingProperties.P_64.Meta
public import DartLean.Slop.Completion.MarotLifting
public import DartLean.Slop.NCAdicCompletion.PowerSeries

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_140` ("Nagata")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000140`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000140`).

`PROP_000140` ("Nagata") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_140.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_140 : MP_10 P_140 := MP_10_of_isMulCommutative P_140 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000140`).

`PROP_000140` ("Nagata") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_140.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_140 : MP_8 P_140 := MP_8_of_isMulCommutative P_140 fun ⟨h, _⟩ ↦ h

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000140`).

"A localization of a Nagata ring is Nagata" — Nagata, *Local Rings*, (36.5)/(36.9); Stacks
[032E](https://stacks.math.columbia.edu/tag/032E) (universally Japanese is stable under
localization); Matsumura, *Commutative Ring Theory*, §31.

This one is **free from the two conjuncts**: DART's `PROP_000140` is transcribed here as
`P_139 ∧ P_64.left` — "universally Japanese (N-2)" and "Noetherian" — and both already have
`MP_9`:

* `MP_9_P_139` (`P_139/Meta.lean`) — the N-2 localization argument, which is the mathematical
  content (a finite-type domain algebra over `Localization S` descends to a finite-type domain
  algebra over `R`, so `R`'s universal Japanese-ness applies);
* `MP_9_P_64` (`P_64/Meta.lean`) — Noetherianness of a localization
  (`IsLocalization.isNoetherianRing`).

So no new mathematics is needed here; the point of recording it is that DART has `METAPROP_000009`
**true** for `PROP_000139` and `PROP_000064` but no record at all for their conjunction
`PROP_000140`, which is a mechanical gap in the DART data. -/
@[dart_metaproperty]
theorem MP_9_P_140 : MP_9 P_140 := by
  dsimp [MP_9, P_140, RingProperty.left]
  intro R _ S _ h
  obtain ⟨hcomm, h139, h64⟩ := h
  exact ⟨inferInstance, MP_9_P_139 S h139, MP_9_P_64 S h64⟩

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000140`).

`MP_8_P_140` is vacuous (a full central idempotent is `1`); `MP_7` allows `e = 0`, whose corner is
the zero ring — which is Noetherian and vacuously universally Japanese, so the `CornerZero.lean`
refutation does not apply.

`PROP_000140` is `commutative_only`, so the corner `eRe` of a Nagata ring is the quotient
`R ⧸ (1 - e)` (`Corner.commQuotientEquiv`, `DartLean/Slop/Matrix/CornerCommQuotient.lean`), and both
conjuncts of DART's definition survive an arbitrary quotient: the N-2 half by
`P139.universallyJapanese_of_finiteType` (`P_139/Meta.lean`; a quotient is a finite-type algebra),
the Noetherian half by `Ideal.Quotient.isNoetherianRing`.  Classically: a quotient of a Nagata
ring is Nagata — Nagata, *Local Rings*, (36.5); Stacks
[032F](https://stacks.math.columbia.edu/tag/032F) (universally Japanese is stable under finite
type). -/
@[dart_metaproperty]
theorem MP_7_P_140 : MP_7 P_140 :=
  MP_7_of_quotient_of_isMulCommutative P_140 (fun ⟨h, _⟩ ↦ h) (by
    intro R _ I h
    obtain ⟨hcomm, ⟨hcomm', hJ⟩, h64⟩ := h
    have hft : Algebra.FiniteType R (R ⧸ I) := inferInstance
    have : IsNoetherianRing R := h64
    exact ⟨inferInstance, ⟨inferInstance, P139.universallyJapanese_of_finiteType hft hJ⟩,
      isNoetherianRing_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I)
        Ideal.Quotient.mk_surjective⟩)

/-! ### Finitely generated algebras -/

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000140`).

Conjunct by conjunct, both halves being already available:

* `P139.universallyJapanese_of_finiteType` (`P_139/Meta.lean`) — this is `MP_15_P_139`, and it is
  tautological in the definition of "universally Japanese";
* `Algebra.FiniteType.isNoetherianRing` — this is `MP_15_P_64`, the Hilbert basis theorem.

Classically: a finite-type algebra over a Nagata ring is Nagata.  Nagata, *Local Rings*, (36.5);
Stacks [032F](https://stacks.math.columbia.edu/tag/032F); Atiyah–Macdonald, Corollary 7.7 (the
Hilbert basis theorem in its finite-type-algebra form).
As with `MP_9_P_140`, the point of recording it is that DART has no `METAPROP_000015` entry for
either conjunct's parent or for the conjunction. -/
@[dart_metaproperty]
theorem MP_15_P_140 : MP_15 P_140 := by
  dsimp [MP_15, P_140, RingProperty.left]
  intro R _ A _ _ _ _ h
  obtain ⟨hcomm, h139, h64⟩ := h
  exact ⟨inferInstance, MP_15_P_139 A h139, MP_15_P_64 A h64⟩

/-! ### Quotients (`MP_4`) -/

/-- **Quotient rings — TRUE.**  DART-unrecorded (`METAPROP_000004` has no record for
`PROP_000140`).

Free from the two conjuncts of `Def.lean`'s `P_139 ∧ P_64.left`, both of which already have
`MP_4`:

* `MP_4_P_139` (`P_139/Meta.lean`) — a finite-type domain algebra over `R ⧸ I` is a finite-type
  domain algebra over `R` (compose the structure maps), so universal Japanese-ness descends;
* `MP_4_P_64` — `isNoetherianRing_of_surjective`.

Classically: a quotient of a Nagata ring is Nagata — Nagata, *Local Rings*, (36.5); Stacks
[032F](https://stacks.math.columbia.edu/tag/032F) (universally Japanese is stable under finite
type, and `R ⧸ I` is even a quotient); Matsumura, *Commutative Ring Theory*, §31.  As with
`MP_9_P_140`/`MP_15_P_140` the point is that DART records the conjuncts but not the conjunction.
`MP_4`'s properness hypothesis `I ≠ ⊤` is not used (the zero ring is Noetherian and vacuously
universally Japanese). -/
@[dart_metaproperty]
theorem MP_4_P_140 : MP_4 P_140 := by
  dsimp [MP_4, P_140, RingProperty.left]
  intro R _ I hI h
  obtain ⟨hcomm, h139, h64⟩ := h
  exact ⟨(MP_4_P_139 I hI h139).1, MP_4_P_139 I hI h139, MP_4_P_64 I hI h64⟩

/-! ## Products (`MP_5`/`MP_6`) -/

universe u

/-- **Finite products — TRUE.**  DART-unrecorded (`METAPROP_000005` has no record for
`PROP_000140`).

Free from the two conjuncts of `Def.lean`'s `P_139 ∧ P_64.left`:

* `MP_5_P_139` (`P_139/Meta.lean`) — the mathematical content: a finite-type *domain* algebra over
  a finite product `∏ᵢRᵢ` is a finite-type domain algebra over a single factor, because the
  coordinate idempotents sum to `1` and an idempotent of a domain is `0` or `1`;
* `MP_5_P_64` (`P_64/Meta.lean`) — Mathlib's `Pi` instance for `IsNoetherianRing` over a finite
  index type.

Classically: a finite product of Nagata rings is Nagata (Nagata, *Local Rings*, (36.5); Stacks
[032F](https://stacks.math.columbia.edu/tag/032F), `Spec` of a finite product being the disjoint
union of the factors' `Spec`s). -/
@[dart_metaproperty]
theorem MP_5_P_140 : MP_5.{u} P_140 := by
  have h139 : MP_5.{u} P_139 := MP_5_P_139
  have h64 : MP_5.{u} P_64 := MP_5_P_64
  dsimp [MP_5, P_140, RingProperty.left] at h139 h64 ⊢
  intro ι _ _ R _ h
  choose hcomm hJ hN using h
  exact ⟨PiSpec.isMulCommutative_pi hcomm, h139 R hJ, h64 R hN⟩

/-! ## Polynomial rings (`MP_12`) -/

/-- **Polynomial rings — TRUE.**  DART-unrecorded (`METAPROP_000012` has no record for
`PROP_000140`).

Immediate from `MP_15_P_140`: `R[X]` is a finite-type `R`-algebra, universal Japanese-ness is
inherited by finite-type algebras by definition, and `R[X]` is Noetherian when `R` is (Hilbert
basis).  This is Nagata's own theorem, Stacks
[0334](https://stacks.math.columbia.edu/tag/0334) (Algebra, Proposition 10.162.15): *`R` is
Nagata `⟺` every finite type `R`-algebra is Nagata `⟺` `R` is universally Japanese and
Noetherian.* -/
@[stacks 0334, dart_metaproperty]
theorem MP_12_P_140 : MP_12 P_140 :=
  MP_12_of_MP_15_of_isMulCommutative P_140 (fun ⟨h, _⟩ ↦ h) MP_15_P_140

/-! ### Power series rings (`MP_14`) — TRUE, `MP_14_P_140` below (via `MP_13_P_140`)

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000140`),
settled via Marot (1980/81).  Formalized as
`MP_14_P_140`, from `MP_13_P_140` and `MP_12_P_140`.

**`MP_14 P_140` is true**, and the reference is a 1975 Marot paper (free on NUMDAM) rather than either of the two candidates the wall guessed at:

> J. Marot, *Sur les anneaux universellement japonais*, Bull. Soc. Math. France **103** (1975)
> 103–111.  **Proposition 3.5** (p. 108): *if `A` is a Noetherian universally Japanese ring, then
> `A[[X₁,…,Xₙ]]` is universally Japanese.*

which is exactly `P_140` (= `P_139 ∧ P_64.left`, i.e. universally Japanese `∧` Noetherian), since
`R⟦X⟧` is Noetherian whenever `R` is.  Prop. 3.5 is a one-line corollary of Marot's main result,
**Proposition 2.3** (p. 107): *`A` a complete Zariski ring, `𝔞` an ideal of definition, `A/𝔞`
universally Japanese `⟹` `A` universally Japanese* — applied to `A = R⟦X⟧`, `𝔞 = (X₁,…,Xₙ)`, using
`X ∈ J(R⟦X⟧)` (Zariski) and `(X)`-adic completeness.  The same fact is the `PSEP` entry for
"Nagata" in the Kurano–Shimomoto table below, attributed there to Marot 1975.

**Do not be misled by the *other* Marot paper** (Marot 1980, *About Nagata rings*,
manuscripta math. **33** (1980) 27–35), which was the one downloaded for this wall.  It concerns a
different, harder question — Grothendieck's lifting problem EGA IV (7.6.8) for `P` =
"geometrically reduced formal fibres" — whose global answer is **negative** (J. Nishimura, J. Math.
Kyoto Univ. **21** (1981) 153–169); Marot 1980 Thm 2.2 recovers a positive answer under an extra
"Akizuki ring" hypothesis.  There is no contradiction with Prop. 2.3: Nishimura refutes the
*weaker* hypothesis "`A_𝔐/𝔞A_𝔐` universally Japanese for every maximal `𝔐`", which is exactly the
question Marot left open on p. 103 of the 1975 paper.

**Not formalized.**  Marot's proof is Noetherian induction on `Spec A` resting on integral closures
in finite field extensions being Noetherian (Lemma 1.2, via Krull-ring/height-one theory).  Mathlib
has no Japanese/Nagata ring API at all, and `P_139.IsJapanese` here is a hand-rolled predicate —
this is a multi-hundred-line development, not a small item.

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
Math.* **91** (1969) 508–528, Thm 3.1); PSEP for Nagata = **Marot 1975** (Marot 1975,
Prop. 3.5); the ✗ for G-ring = **Nishimura**, *Ideal-adic completion of Noetherian rings*, J. Math.
Kyoto Univ. **21** (1981) 153–169.  (Their `LP ⟹ PSEP` is immediate; `ICP ⟺ PSEP` holds for every
`P` here because all six classes are closed under both polynomial extension and homomorphic
images, and `A[[x]]` *is* the `(x)`-adic completion of `A[x]`.)
 -/

/-! ### Adic completion (`MP_13`) -/

/-- **Adic completion — TRUE.**  DART-unrecorded.

J. Marot, *Sur les anneaux universellement japonais*, Bull. Soc. Math. France **103** (1975)
103–111, **Proposition 3.3** (p. 108): *`A` Noetherian, `A/𝔍` universally Japanese ⟹ the
`𝔍`-adic completion `Â` is universally Japanese*.  For `R` Nagata (`P_140`), `R ⧸ I` is
universally Japanese, and `R̂` is Noetherian (`MathlibPRs/PR38331`), so `R̂` is Nagata.  The proof
is `DartLean.P_139_adicCompletion` (`DartLean/Slop/Completion/MarotLifting.lean`).

Its two big inputs are Nagata's theorem `P_139_of_isN2_quotient` (Stacks 0334,
`DartLean/Slop/Excellence/NagataTheorem.lean`) and Marot's Lemma 1.2 `isNoetherianRing_integralClosure_of_forall_isN2`
(`DartLean/Slop/Excellence/MoriNagata.lean`). -/
@[dart_metaproperty]
theorem MP_13_P_140 : MP_13 P_140 := by
  intro R _ I _ _ hP
  obtain ⟨hcomm, hJ, hN⟩ := hP
  let _ : CommRing R := IsMulCommutative.instCommRing
  have : IsNoetherianRing R := hN
  refine P_140.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  exact ⟨inferInstance, P_139_adicCompletion I hJ, (inferInstance : IsNoetherianRing _)⟩

/-- **Power series — TRUE** (Marot, Proposition 3.5): from `MP_13_P_140` and `MP_12_P_140`, since
`R⟦X⟧` is the `(X)`-adic completion of `R[X]`. -/
@[dart_metaproperty]
theorem MP_14_P_140 : MP_14 P_140 := MP_14_of_MP_12_of_MP_13 MP_12_P_140 MP_13_P_140

end DartLean
