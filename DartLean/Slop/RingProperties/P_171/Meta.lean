module

public import DartLean.Slop.RingProperties.P_171.Def
public import DartLean.Slop.RingProperties.P_170.Meta
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Completion.AdicCompletionLinearlyCompact

@[expose] public section

universe u

namespace DartLean

/-! # Metaproperties of `P_171` ("maximal ring")

**DART-unrecorded.** DART's `metaproperties.yaml` has no record (neither `true` nor `false`) of
`METAPROP_000010` (the center) for `PROP_000171`; the declaration below is a *suggestion* for DART rather than a correction of it. -/

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000171`).

`PROP_000171` ("maximal ring") is `commutative_only: true` in DART, and this repo formalizes it
via `SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_171.left R` already forces `R` commutative.
For a commutative ring `Subring.center R = ⊤ ≃+* R` (`centerRingEquivOfComm`), so
`well_defined` transports the property straight back onto the center. -/
@[dart_metaproperty]
theorem MP_10_P_171 : MP_10 P_171 := MP_10_of_isMulCommutative P_171 fun ⟨h, _⟩ ↦ h

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000171`).

`PROP_000171` ("maximal ring") is `commutative_only: true` in DART, and this repo formalizes it via
`SymmetricRingProperty.ofCommRingProperty`: `ofCommRingProperty` existentially quantifies an `IsMulCommutative R` witness inside
`toPred`, so `P_171.left R` already forces `R`
commutative.  Every idempotent of a commutative ring is central, and a *full* central idempotent
is forced to be `1` (`eq_one_of_full_of_central`), so the only corner `MP_8` can ask about is
`1·R·1 ≃+* R` itself.  See `DartLean.MP_8_of_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_8_P_171 : MP_8 P_171 := MP_8_of_isMulCommutative P_171 fun ⟨h, _⟩ ↦ h

/-! ### Localizations (`MP_9`) — REFUTED

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000171`).

`MP_9 P_171` is **false**; formalized as `not_MP_9_P_171` in `P_171/MetaRefutations.lean`.  Linear compactness is a
*completeness* condition, and localizing a complete local ring at a non-maximal element opens up
infinitely many new maximal ideals with nothing to glue them together.

**Witness.**  `R = k⟦x, y⟧`, `S = {xⁿ : n ∈ ℕ}`, `T := Localization S = R[1/x]`.

* `P_171.left R` holds: `R` is a complete Noetherian local ring, and a complete Noetherian local
  ring is linearly compact in the discrete topology (every ideal is `𝔪`-adically closed by Krull
  intersection, and `R = lim R ⧸ 𝔪ⁿ` with each `R ⧸ 𝔪ⁿ` Artinian, hence linearly compact) —
  Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90; Brandal,
  *Commutative rings whose finitely generated modules decompose*, LNM **723**, Ch. I.  DART's own
  ring table agrees on the 1-dimensional instances: `RING_000027` (`ℝ⟦x⟧`), `RING_000184`
  (`ℚ⟦x⟧`), `RING_000084` (`ℤ₂`) all carry `PROP_000171`.
* Side condition: `R` is a domain and `x ≠ 0`, so `0 ∉ S` and `T` is nontrivial.
* `¬ P_171.left T`.  `R` is a 2-dimensional regular local ring, hence a UFD, and the elements
  `fₙ := y - xⁿ` (`n ≥ 1`) are pairwise non-associate primes missing every power of `x`, so
  `𝔪ₙ := fₙ·T` is an infinite family of *distinct maximal* ideals of `T` (the same computation
  as `not_MP_9_P_115`).  Now take the system of congruences indexed by `n ≥ 1`

      x ≡ cₙ  (mod 𝔪ₙ),   cₙ := 0 for n odd,  cₙ := 1 for n even.

  It is **finitely solvable**: distinct maximal ideals are pairwise comaximal, so any finite
  subsystem is solved by CRT.  It has **no solution**: a solution `z` would lie in `𝔪ₙ = fₙ·T` for
  every odd `n`, i.e. be divisible by infinitely many pairwise non-associate primes of the UFD `T`,
  forcing `z = 0`; but then `0 - 1 = -1 ∈ 𝔪₂`, contradicting properness.  So `T` is not linearly
  compact.

**Structural reading — and the route a Lean proof should take.**  A linearly compact commutative
ring is semiperfect, hence *semilocal* (Zelinsky, op. cit.; Leptin, *Linear kompakte Moduln und
Ringe*, Math. Z. **62** (1955) 241–267), and localization freely manufactures rings with infinitely
many maximal ideals — so `MP_9` is hopeless for this property and for anything implying linear
compactness.  The congruence system above is the self-contained form of that observation (it needs
only "a nonzero element of a UFD has finitely many prime divisors"), but **both halves are already
in this repo and a formalization should use them rather than the hand argument**:

* `isLinearlyCompact_of_isAdicComplete` (`DartLean/Slop/Completion/LinearCompactComplete.lean`): a complete
  Noetherian local ring is linearly compact — this is `P_171.left R` for the witness;
* `finite_setOf_isMaximal_of_isLinearlyCompact`, and for a domain the sharper
  `isLocalRing_of_isLinearlyCompact` / `eq_of_isMaximal_of_isLinearlyCompact`
  (`DartLean/Slop/Completion/AlmostMaximalDomain.lean`): a linearly compact commutative ring has finitely many
  maximal ideals, and a linearly compact commutative *domain* is local.  Since `T = R[1/x]` is a
  domain with the two distinct maximal ideals `(y - x)` and `(y - x²)`, `isLocalRing_of_isLinearlyCompact`
  alone gives `¬ P_171.left T` — no congruence system needed.

What is missing for an actual Lean theorem is only the *witness ring*: `k⟦x, y⟧` as a complete
Noetherian local ring (Mathlib has `PowerSeries` and its Noetherianity, but not the adic
completeness of the maximal ideal of a two-variable power series ring), plus the identification of
its height-one primes.  That is the whole cost, and it is shared with `P_174`/`P_169` and with the
`P_115` family.

**What survives.**  Quotients do work: `MP_4 P_171` and `MP_7 P_171` are the honest metaproperties
here (a quotient of a linearly compact ring is linearly compact).  Note also the contrast with
`P_164`/`P_165` (maximal / almost maximal *valuation* rings): a uniserial ring is local and stays
local under localization, so this counterexample cannot be run there — see the note in
`P_164/Meta.lean`. -/

/-- **Arbitrary corners.**  DART-unrecorded (`METAPROP_000007` has no record for `PROP_000171`).

`PROP_000171` ("maximal ring") is by definition "commutative and linearly compact", i.e.
`IsMulCommutative R ∧ P_170.left R`, so `MP_7` splits into its two conjuncts:

* a corner of a commutative ring is commutative (Mathlib's `CommRing` instance on
  `IsIdempotentElem.Corner`), and
* linear compactness passes to *every* corner, full or not — the fullness-free `MP_7_P_170`
  (`P_170/Meta.lean`), which pushes a finitely-solvable congruence system up along
  `Corner.spanIdeal` and truncates the solution with the Peirce projection.

Note this is the one metaproperty in the "linear compactness" family that survives: `MP_9` is
refuted above (localization manufactures maximal ideals), while `MP_7` is fine because for a
commutative ring `eRe ≅ R ⧸ (1 - e)` is a *quotient*, and a quotient of a linearly compact ring is
linearly compact — the `e = 0` degenerate case being the zero ring, which solves every system.
Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90. -/
@[dart_metaproperty]
theorem MP_7_P_171 : MP_7 P_171 := by
  dsimp [MP_7, P_171, RingProperty.left]
  rintro R _ e he ⟨hcomm, h170⟩
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact ⟨CommMagma.to_isCommutative, MP_7_P_170 he h170⟩

/-! ### Finite products (`MP_5`) — **TRUE**; arbitrary products (`MP_6`) — **FALSE**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000171`).

`P_171` is *definitionally* `P_170.left` wrapped in commutativity
(`P_171 = .ofCommRingProperty (fun R ↦ P_170.left R) P_170.well_defined`), so this is literally the
same mathematical fact as `MP_5_P_170`/`not_MP_6_P_170` (`P_170/Meta.lean`,
`P_170/MetaRefutations.lean`): a finite product of commutative rings is commutative, and
`MP_5_P_170` supplies the linear-compactness half; for
`MP_6`, `∏_ℕ 𝔽₂` is commutative but `DartLean.not_P_170_left_booleanWitness` shows it isn't linearly compact, so
`not_MP_6_P_170` (which overturned this file's own earlier "believed true" guess, based on
Zelinsky's *product-topology* theorem — `P_170` is discrete linear compactness, strictly stronger
and not productive) refutes `P_171` too, via the same `𝔽₂`/`BooleanWitness` pair. -/
@[dart_metaproperty]
theorem MP_5_P_171 : MP_5.{u} P_171 := by
  dsimp [MP_5, RingProperty.left]
  intro ι _ _ R _ hR
  have hcomm : ∀ i, IsMulCommutative (R i) := fun i => (hR i).1
  exact ⟨inferInstance, MP_5_P_170 R (fun i => (hR i).2)⟩

/-- **`ℤ` is not a maximal ring**: it is commutative but not linearly compact
(`not_P_170_intWitness`).  This is what refutes `MP_5` for `P_174`. -/
theorem not_P_171_intWitness : ¬ P_171.left IntWitness.{u} :=
  fun h => not_P_170_intWitness h.2

/-! ### Quotients (`MP_4`) — **TRUE**

DART-unrecorded (`METAPROP_000004` has no record for `PROP_000171`).  This is the metaproperty the `MP_9` note above already flagged as "what survives".

`PROP_000171` ("maximal ring") is `IsMulCommutative R ∧ P_170.left R`, so `MP_4` splits into its
two conjuncts, both of which descend along the quotient surjection `I.ringCon.mk'`:

* commutativity — `Function.Surjective.isMulCommutative`;
* linear compactness — `MP_4_P_170` (`P_170/Meta.lean`), i.e.
  `IsLinearlyCompact.ofRingHom_surjective`, Zelinsky's Proposition 2 read over the quotient ring.

Classically: a quotient of a maximal (= commutative linearly compact) ring is maximal.  Zelinsky,
*Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90; Kaplansky, *Modules over
Dedekind rings and valuation rings*, Trans. AMS **72** (1952) 327–340, §III.  Compare
`MP_4_P_164`/`MP_4_P_165` (maximal / almost maximal *valuation* ring), where the same congruence
argument is combined with quotient-stability of uniseriality.

`MP_4`'s properness hypothesis `I ≠ ⊤` is not used: the zero ring is commutative and solves every
congruence system. -/
@[dart_metaproperty]
theorem MP_4_P_171 : MP_4 P_171 := by
  dsimp [MP_4, P_171, RingProperty.left]
  rintro R _ I hI ⟨hcomm, h170⟩
  exact ⟨I.ringCon.mk'_surjective.isMulCommutative, MP_4_P_170 I hI h170⟩

/-! ### `MP_14` (power series rings) is **FALSE** for `P_171` — REFUTED

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000171`).  **Now formalized** as `not_MP_14_P_171` (`P_171/MetaRefutations.lean`,
engine `DartLean/Slop/Rings/R_100071/Def.lean`).

`P_171` is *definitionally* `P_170.left` wrapped in commutativity, so this is literally the same
mathematical fact as `not_MP_14_P_170` (`P_170/MetaRefutations.lean`) — **and that
refutation's witness is already commutative**, so it transfers with nothing to check:

> `V = k[[t^(ℚ≥0)]]`, a maximal valuation domain with dense value group `ℚ`.  `V` is linearly
> compact (Zelinsky, *Linearly compact modules and rings*, Amer. J. Math. **75** (1953) 79–90,
> Thm 4: a valuation ring is linearly compact in the discrete topology iff it is maximal in
> Kaplansky's sense), hence `P_171.left V`.  `V⟦X⟧` is not: with `cᵢ ∈ 𝔪`, `v(cᵢ) = 1/(i+1) ↓ 0`,
> the system `x ≡ 0 (mod 𝔪·V⟦X⟧)`, `x ≡ Σ_{i<n} cᵢXⁱ (mod Xⁿ V⟦X⟧)` is finitely solvable but its
> only coefficientwise candidate `Σᵢ cᵢXⁱ` is not in `𝔪·V⟦X⟧` (a *finite* sum `Σⱼ aⱼgⱼ` bounds all
> coefficient valuations below by `min v(aⱼ) > 0`).

**Restricted positive statement, unrefuted** (same as for `P_170`): `MP_14 P_171` *does* hold on
the Noetherian locus.  A commutative linearly compact Noetherian ring is a finite product of
complete Noetherian local rings, and `R⟦X⟧` is then again complete Noetherian local, hence
linearly compact (`isLinearlyCompact_of_isAdicComplete`,
`DartLean/Slop/Completion/LinearCompactComplete.lean`).  The only obstruction is `X`-adic closedness of the
ideals of `R⟦X⟧`, which is Krull's theorem for Noetherian `R` and fails exactly when `R` has a
non-finitely-generated ideal.

So no Artinian, complete-local, or finite witness can refute this cell — in particular the
`Z4Witness`/`PSDvrWitness` pair that settles `PROP_000164`/`PROP_000165`/`PROP_000168` here is
useless, since `(ℤ/4)⟦X⟧` and `k⟦t, X⟧` are both complete Noetherian local.  `MP_12` is
DART-recorded false, for the cruder reason that `k[X]` already fails (a finitely solvable system
of interpolation congruences over an infinite field has no polynomial solution). -/

/-- **`MP_13` (adic completion) is TRUE for `P_171` (maximal ring).**  DaRT-unrecorded.  As for
`P_170`: `R̂ ≅ R ⧸ ⋂ₙ Iⁿ` (`adicCompletionEquivOfP_170`), a quotient of a linearly compact ring. -/
@[dart_metaproperty]
theorem MP_13_P_171 : MP_13 P_171 := fun {R} _ I _ _ h => by
  have := h.1
  let _ : CommRing R := IsMulCommutative.instCommRing
  refine P_171.well_defined (NCAdicCompletion.equivAdicCompletion I).symm ?_
  obtain ⟨_, h⟩ := h
  exact ⟨inferInstance,
    P_170.well_defined (adicCompletionEquivOfP_170 h I) (P_170_left_quotient h _)⟩

end DartLean
