module

public import DartLean.Slop.Rings.R_147.Properties
public import DartLean.Slop.RingProperties.P_175.Def
public import DartLean.Slop.Rings.R_63.Properties
public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.Framework.NoncommutativeMatrixMorita
public import DartLean.Slop.Rings.R_63.P_175
public import DartLean.Slop.Valuation.SquareZeroArithmetical

@[expose] public section

/-! # Hand-written refutations for `P_175` -/

namespace DartLean

/-- `(∀ i : PairIndex, ULift R_145) ≃+* ULift R_147` (`R_147 = R_145 × R_145`). -/
private def piPairULiftEquiv147_175.{u} :
    (∀ _ : PairIndex.{u}, ULift.{u} (R_145 .default)) ≃+* ULift.{u} (R_147 .default) where
  toFun f := ULift.up ((f ⟨0⟩).down, (f ⟨1⟩).down)
  invFun p i := ULift.up (![(p.down : R_145 .default × (R_145 .default)).1, (p.down : R_145 .default
      × (R_145 .default)).2] i.down)
  left_inv f := by
    funext i; rcases i with ⟨i⟩; fin_cases i <;> rfl
  right_inv p := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- DaRT: `PROP_000175` does not satisfy `METAPROP_000005` (finite products), witnessed by
`RING_000147 = R_145 × R_145`: `R_145` has `P_175` (`P_175_R_145`) but its square does not
(`not_P_175_R_147`). -/
@[dart_metaproperty]
theorem not_MP_5_P_175.{u} : ¬ MP_5.{u} P_175 := by
  intro hMP
  have hP := hMP (ι := PairIndex.{u}) (fun _ => ULift.{u} (R_145 .default))
    (fun _ => P_175.ulift_iff.mpr (P_175_R_145 .default))
  exact (not_P_175_R_147 .default) (P_175.ulift_iff.mp (P_175.well_defined piPairULiftEquiv147_175
      hP))

/-! ## Arbitrary corners (`MP_7`) — REFUTED

DART-unrecorded (`METAPROP_000007` has no record for `PROP_000175`); formalized once `RING_000063` became available as a witness.

`MP_7` places no restriction on the idempotent, so `e = 0` is legal, and `0·R·0` is the **zero
ring** (`subsingleton_corner_zero`, `DartLean/Slop/Matrix/CornerZero.lean`).  Here `P_175` asks for a
nonzero prime ideal `P ≠ ⊥`, and the zero ring has no nonzero ideal at all, so the zero
ring fails `P_175` and `MP_7 P_175` is false — the refutation is structural, with no
ring-theoretic content, and it says nothing about `MP_8` below, which forbids `e = 0`
(`ne_zero_of_full`).

That `e = 0` counts is DART's own convention: DART records `METAPROP_000007` **false** for
`PROP_000002` (division ring), `PROP_000054` (field) and `PROP_000044` (IBN), whose only
possible counterexample is exactly this one.
-/

/-- A `?`-ring is nontrivial: it has an ideal `P ≠ ⊥`, and in a subsingleton ring every ideal is
`⊥`. -/
theorem not_P_175_of_subsingleton {R : Type u} [Ring R] (h : Subsingleton R) :
    ¬ P_175 R := by
  rintro ⟨hc, h159, ⟨P, hP0, hrest⟩, hnl⟩
  exact hP0 (le_antisymm (fun x _ => by
    rw [Submodule.mem_bot, Subsingleton.elim x (0 : R)]) bot_le)

/-- **Arbitrary corners — REFUTED.**  `e = 0` is a legal idempotent and `0·R·0` is the zero ring,
which is not a `?`-ring; the witness that some ring *is* one is `RING_000063`
(`P_175_R_63`). -/
@[dart_metaproperty]
theorem not_MP_7_P_175 : ¬ MP_7.{u} P_175 :=
  not_MP_7_of_fails_on_subsingleton (fun h => not_P_175_of_subsingleton h) P_175_R_63.{u}

/-! ### Localizations (`MP_9`) — REFUTED

DART-unrecorded (`METAPROP_000009` has no record for `PROP_000175`).

`MP_9 P_175` is **false**, and *definitionally* so: DART's definition of a "?-ring" lists
"**`R` is not local**" as its fourth condition (the `¬ IsLocalRing R` conjunct in `P_175/Def.lean`).
Localizing at the complement of a maximal ideal produces a local ring, so the property cannot
survive an arbitrary localization.

**Witness.**  Any `?`-ring `R` — DART records `RING_000063`, `RING_000145` and `RING_000146` as
having `PROP_000175` — together with `S := Ideal.primeCompl M` for a maximal ideal `M` of `R`.

* `P_175.left R` holds by choice of `R`.
* `Localization S = Localization.AtPrime M` is nontrivial (`M` proper, so `0 ∉ S`).
* `Localization.AtPrime M` is local, so the fourth conjunct fails and
  `¬ P_175.left (Localization S)`.

Note this says nothing about the three substantive conjuncts.  Arithmeticity (`P_159`) *does*
localize (`MP_9_P_159` is proved in `P_159/Meta.lean`), and the unique-minimal-prime clause is
stable under localization whenever the minimal prime survives; it is the `h`-local clause on `R ⧸ P`
that would be the real question — and that one is *also* false, see `not_MP_9_P_166`
(`P_166/MetaRefutations.lean`) for an explicit counterexample to `h`-locality under localization.

Same family note as `PROP_000167` (torch): a "not local" clause makes `MP_9`
automatically false. -/

/-- **Localizations — REFUTED.**  `RING_000063` is a `?`-ring (`P_175_R_63`); localizing it at the
complement of any maximal ideal produces a *local* ring, and "not local" is `PROP_000175`'s fourth
clause. -/
@[dart_metaproperty]
theorem not_MP_9_P_175 : ¬ MP_9.{u} P_175 := by
  intro h
  obtain ⟨m, hm⟩ := Ideal.exists_maximal R_63.{u}
  have hmp : m.IsPrime := hm.isPrime
  have := hmp
  have hloc : IsLocalRing (Localization.AtPrime m) := Localization.AtPrime.isLocalRing m
  have : Nontrivial (Localization (Ideal.primeCompl m)) :=
    inferInstanceAs (Nontrivial (Localization.AtPrime m))
  obtain ⟨hc, h159, hP, hnl⟩ := h (Ideal.primeCompl m) P_175_R_63.{u}
  exact hnl hloc

/-! ### Morita invariance (`MP_1`) and matrix rings (`MP_2`) — **REFUTED**

DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000175`).  The witness is `RING_000063`
(`DartLean/Slop/Rings/R_63/`).

The mathematics is settled and is the same one-line argument that kills every `commutative_only`
DART property: `PROP_000175` ("?-ring") is `commutative_only: true` and is built here via
`SymmetricRingProperty.ofCommRingProperty`, so `P_175.left R` forces `IsMulCommutative R`, while
`Matrix (Fin 2) (Fin 2) R` is never commutative once `R` is nontrivial
(`not_isMulCommutative_matrix_two`, `DartLean/Slop/Framework/NoncommutativeMatrixMorita.lean`).  `MP_2` at
`n = 2` and `MP_1` via `IsMoritaEquivalent.matrix` would both have to produce exactly that ring.
Commutativity is the textbook example of a non-Morita-invariant property (Lam, *Lectures on
Modules and Rings*, §18).

**The witness.**  Both `not_MP_1_of_forces_mulComm` and `not_MP_2_of_forces_mulComm` need a
*nontrivial ring in `Type u`* satisfying the property.  Fields and other cheap witnesses are
excluded by definition, since `P_175`'s predicate demands `¬ IsLocalRing R` together with a
*nonzero* unique minimal prime, and a field is local with `⊥` its only prime.

**The witness is elementary and is DART's own `RING_000063` — NOT a torch ring**.  `RING_000063` is the trivial extension

```
R := T(ℤ, ℤ(2^∞)) = TrivSqZeroExt ℤ (ℚ ⧸ ℤ_(2)),      ℚ ⧸ ℤ_(2) ≅ ℤ(2^∞) the Prüfer 2-group,
```

with `PROP_000175` recorded `true` (`CITE_000550`) and `PROP_000167` recorded **`false`**.  All
four clauses were re-verified, and the verification is short:

* **Ideals.**  Writing `M := ℤ(2^∞)`, an ideal `I` of `R` with a member `(a, m)`, `a ≠ 0`,
  contains `(a,m)·(0,x) = (0, a·x)` for every `x ∈ M`, and `a·M = M` because `M` is **divisible**;
  so `I = aℤ ⋉ M`.  Otherwise `I ⊆ 0 ⋉ M`, i.e. `I = 0 ⋉ N` for a subgroup `N ≤ M`.  Hence
  `Ideal R ≅ (ideals of ℤ) ⊔ (chain of subgroups of M)`, glued along `0 ⋉ M`.
* **(1) arithmetical.**  Cleanest via the *elementwise* criterion `ArithCriterion`
  (`DartLean/Slop/Distributive/ArithmeticalCriterion.lean`, `P_159_iff_arithCriterion`): given
  `a = (a₀,a₁)`, `b = (b₀,b₁)` with `a₀, b₀ ≠ 0`, put `d = gcd(a₀,b₀)`, `a₀ = dα`, `b₀ = dβ`,
  `xα + yβ = 1`, and take `s = (xα, 0)`, `t = (yβ, 0)`, `u = (xβ, u₁)`, `v = (yα, v₁)` where
  `u₁, v₁` solve `dα·u₁ = -x(βa₁ - αb₁)` and `dβ·v₁ = y(βa₁ - αb₁)` — solvable exactly because
  `M` is divisible.  If `a₀ = 0` take `s = 0`, `t = 1`, `u = 0`, `v = (0, v₁)` with `b₀v₁ = a₁`
  (again divisibility); symmetrically for `b₀ = 0`.  Divisibility of `M` is not an accident: the
  `a₀ ≠ 0 = b₀` case *forces* `b₁ ∈ a₀M`, so any witness of this shape has divisible `M`.
* **(2)** `P := 0 ⋉ M` is `TrivSqZeroExt.kerIdeal`; `P² = ⊥` (`kerIdeal_sq`) so `P` lies in every
  prime, `R ⧸ P ≅ ℤ` is a domain so `P` is prime, `P ≠ ⊥` since `M ≠ 0`, and the ideals below `P`
  are the subgroups of `M`, i.e. `0 ⊂ ℤ/2 ⊂ ℤ/4 ⊂ ⋯ ⊂ M` — a chain, so `P` is uniserial.
* **(3)** `R ⧸ P ≅ ℤ`, an `h`-local domain: already Lean, `isHLocal_hlIntWitness`
  (`P_166/Meta.lean`), transported by `DartLean.IsHLocal.of_ringEquiv'`.
* **(4)** `¬ IsLocalRing R`: a quotient of a local ring is local and `ℤ ≅ R ⧸ P` is not.

`R` is **Bézout but not a principal ideal ring** (`0 ⋉ M` is not cyclic), matching DART's own
`PROP_000067`-true / `PROP_000066`-false rows for `RING_000063`, and it is **not** a torch: its
localization at the maximal ideal `2ℤ ⋉ M` is `ℤ_(2) ⋉ (ℚ/ℤ_(2))`, which fails *almost maximality*
because `ℤ_(2)` is not `2`-adically complete (a Cauchy-but-divergent `rᵢ` makes the pairwise
soluble system `x ≡ rᵢ mod (2ⁱ) ⋉ M` insoluble).  At every other maximal ideal `qℤ ⋉ M` the
localization is just `ℤ_(q)` — `M` dies, since `2ᵏ` kills each element and `2ᵏ` is inverted — so
those localizations *are* almost maximal
(`isAlmostMaximalValuation_of_isArtinianRing_of_preValuationRing`,
`DartLean/Slop/Rings/R_10/ArtinianChainWitness.lean`).  See `not_MP_9_P_167`
(`P_167/MetaRefutations.lean`) for why that failure is unavoidable for any ring of this shape.

**This is formalized** in three files:

* `DartLean/Slop/Modules/PruferTwoGroup.lean` — `ℤ(2^∞) = ℚ ⧸ ℤ_(2)` with
  `ℤ_(2) = {q | ∃ b odd, b·q ∈ ℤ}` a `Submodule ℤ ℚ`.  Divisibility is inherited from `ℚ`;
  uniseriality is reduced to *cyclic* comparability (`submodule_le_total_of_cyclic_comparable`)
  and then to the normal form `x ∈ ℤ ∙ (1/2^k)` (`Pru2.exists_e_span`), whose only input is that
  an odd integer is invertible mod `2^k`.
* `DartLean/Slop/Idealization/TrivialExtensionOverInt.lean` — `T(ℤ, M)` for a divisible uniserial `M`:
  `ArithCriterion`, the `kerIdeal` facts, `T(ℤ, M) ⧸ (0 ⋉ M) ≃+* ℤ`, and non-locality.
* `DartLean/Slop/Rings/R_63/` — the ring itself and `P_175_R_63`.

The remark that `MP_1`/`MP_2` "become one-liners once `P_175.left` holds of a `Type u` witness"
was accurate: see the two theorems below. -/

/-- **Matrix rings — REFUTED**, same witness and same obstruction at `n = 2`. -/
@[dart_metaproperty]
theorem not_MP_2_P_175 : ¬ MP_2.{u} P_175 :=
  not_MP_2_of_forces_mulComm (fun ⟨h, _⟩ ↦ h) P_175_R_63.{u}

/-! ### Polynomial rings (`METAPROP_000012`) and power series rings (`METAPROP_000014`) —
**REFUTED**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000175`); formalized with the `RING_000063` witness.

**The route actually taken** is the *arithmeticity* clause, not the `h`-local one: a `?`-ring has
a nonzero minimal prime `P` with `P² = ⊥` (`P ⊆ Nil R` and `P` is the minimal prime), so it has a
nonzero `c` with `c² = 0` — for `RING_000063`, `c = inr m` in `0 ⋉ ℤ(2^∞)`.  Over such a ring
neither `R[X]` nor `R⟦X⟧` is arithmetical (`not_arithCriterion_polynomial` /
`not_arithCriterion_powerSeries`, `DartLean/Slop/Valuation/SquareZeroArithmetical.lean`): applying the
elementwise criterion to `a = X`, `b = c` gives `s₀c = 0`, `t₀ = v₁c` and `s₀ + t₀ = 1`, whence
`c = s₀c + t₀c = v₁c² = 0`.  Three coefficient extractions, no localization, no `h`-local theory.

**The original obstruction** (the `h`-local clause) is recorded below because it is stronger — it
shows the failure is not special to nilpotents.  A `?`-ring `R` is by definition **not local** and
has a prime `P`
contained in *every* prime with `R ⧸ P` an `h`-local domain.  Neither condition survives the
extension, because of the following (`P_166/Meta.lean`, `not_isHLocal_of_surjective`):

> Let `S` be `R[X]` or `R⟦X⟧` and let `π : S → R` be evaluation at `0`, resp. `constantCoeff`.
> Suppose `S` satisfies the `?`-clause, i.e. `S` has a prime `P'` contained in every prime of `S`
> with `S ⧸ P'` an `h`-local domain.  Put `𝔮 := π⁻¹(P)`, a prime of `S` (its quotient is
> `R ⧸ P`, a domain).  Then `X ∈ 𝔮` and `X ∉ P'` (because `P' ⊆ Nil S` and `X` is not
> nilpotent), so `𝔮 ⧸ P'` is a **nonzero prime** of the `h`-local domain `S ⧸ P'`.  The maximal
> ideals of `S` containing `𝔮` are exactly the `π`-preimages of the maximal ideals of `R`
> containing `P` — that is, *all* of them, since `P` lies in every prime of `R`; the
> preimage map is injective on ideals containing `ker π`.  So `R` local is forced by the
> `h`-local uniqueness clause, contradicting "`R` is not local".

(For `R⟦X⟧` the maximal-ideal correspondence is even more immediate: `X ∈ J(R⟦X⟧)` always
(`PowerSeriesJacobson.lean`), so *every* maximal ideal of `R⟦X⟧` is `constantCoeff⁻¹(𝔪)`.)

So neither `R[X]` nor `R⟦X⟧` is ever a ?-ring when `R` is one — indeed the argument shows a
polynomial or power series ring over a **non-local** ring never satisfies the
"`h`-local domain modulo the minimal prime" clause at all.  Independently, condition
(1) (arithmetical, i.e. locally uniserial) also fails: with `a ≠ 0` nilpotent in `R` (`P ≠ ⊥`
supplies one), the ideals `(X)`
and `(a)` are incomparable in `S` localized at any maximal ideal over `X` — comparing the
bottom two coefficients of `s·X = a·f` resp. `s·a = X·f` with `s` a unit at that maximal ideal
forces `a` to be a unit, resp. `a = 0` — so the localizations are not uniserial and hence not
(almost maximal) valuation rings.

Vámos, *Sheaf-theoretical methods in the solution of Kaplansky's problem*, in *Applications of
Sheaves*, LNM 753 (1979) 732–738 (the original torch construction); Brandal,
*Commutative rings whose finitely generated modules decompose*, LNM 723 (1979), §§2–4;
Matlis, *Cotorsion modules*, Mem. AMS 49 (1964) (`h`-local domains).
-/

/-- **Polynomial rings — REFUTED.**  `R_63[X]` is not arithmetical, because `R_63` has a nonzero
element of square zero (`0 ⋉ ℤ(2^∞)` is a square-zero ideal). -/
@[dart_metaproperty]
theorem not_MP_12_P_175 : ¬ MP_12.{u} P_175 := by
  intro h
  obtain ⟨c, hc0, hc2⟩ := TrivInt.exists_ne_zero_sq_eq_zero (M := Pru2.PruferTwo.{u})
  obtain ⟨hcomm, h159, hP, hnl⟩ := h P_175_R_63.{u}
  exact not_arithCriterion_polynomial (R := R_63.{u}) hc0 hc2
    ((P_159_iff_arithCriterion _).mp h159)

open PowerSeries in
/-- **Power series rings — REFUTED**, same square-zero obstruction read at the bottom two
coefficients. -/
@[dart_metaproperty]
theorem not_MP_14_P_175 : ¬ MP_14.{u} P_175 := by
  intro h
  obtain ⟨c, hc0, hc2⟩ := TrivInt.exists_ne_zero_sq_eq_zero (M := Pru2.PruferTwo.{u})
  obtain ⟨hcomm, h159, hP, hnl⟩ := h P_175_R_63.{u}
  exact not_arithCriterion_powerSeries (R := R_63.{u}) hc0 hc2
    ((P_159_iff_arithCriterion _).mp h159)

/-- **`MP_13` (adic completion) is FALSE for `P_175` (?-ring).** DaRT-unrecorded.
`R_63 = T(ℤ, ℤ(2^∞))` is a ?-ring (`P_175_R_63`) with coprime non-units `2`, `3`; its `(6)`-adic
completion has a nontrivial idempotent (`not_MP_13_of_isCoprime_self`), whereas a ?-ring has a prime
below every prime and so no nontrivial idempotent. -/
@[dart_metaproperty]
theorem not_MP_13_P_175.{u} : ¬ MP_13.{u} P_175 :=
  not_MP_13_of_isCoprime_self P_175_R_63.{u} (a := 2) (b := 3) ⟨-1, 1, by norm_num⟩
    R_63_not_isUnit_two R_63_not_isUnit_three
    fun S _ x hx h0 h1 hP => by
      obtain ⟨_, _, ⟨P, _, hPp, hPmin, _⟩, _⟩ := hP
      rcases eq_zero_or_one_of_prime_le_all hPp hPmin hx with h | h
      exacts [h0 h, h1 h]

end DartLean
