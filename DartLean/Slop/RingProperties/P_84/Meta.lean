module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_84.Def
public import DartLean.Slop.Framework.QuotientCorrespondence
public import DartLean.Slop.Framework.CenterMetaProperty
public import DartLean.Slop.Framework.LocalizationMetaProperty
public import DartLean.Slop.Matrix.CornerMetaProperty
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

universe u

namespace DartLean

/-!
DART records a single positive metaproperty for `PROP_000084` ("duo ring", every left ideal is
two-sided): `METAPROP_000004` (passes to quotient rings).

Same reduction as `P_76`: identify `I.ringCon.Quotient` with `R ⧸ I.asIdeal` via
`TwoSidedIdeal.ringConQuotientRingEquiv`, then for an ideal `J : Ideal (R ⧸ I.asIdeal)`, pull it
back along the surjective quotient map `π` to `J.comap π : Ideal R`, which is two-sided by
hypothesis on `R`; push the two-sidedness back forward using `J = map π (comap π J)`.
-/

@[dart_metaproperty]
theorem MP_4_P_84 : MP_4 P_84 := by
  dsimp [MP_4]
  intro R _ I hI h
  apply P_84.well_defined (TwoSidedIdeal.ringConQuotientRingEquiv I).symm
  dsimp [P_84] at h ⊢
  intro J
  set π := Ideal.Quotient.mk I.asIdeal with hπ
  have hsurj : Function.Surjective π := Ideal.Quotient.mk_surjective
  have h2 : (J.comap π).IsTwoSided := h (J.comap π)
  rw [← Ideal.map_comap_of_surjective π hsurj J]
  infer_instance

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000084`).

Degenerate: *every* commutative ring is duo (every ideal of a commutative ring is two-sided), and
the center of any ring is commutative, so the hypothesis on `R` is never used. -/
theorem P_84_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_84.left R := by
    let _ : CommRing R := IsMulCommutative.instCommRing
    intro I
    infer_instance

@[dart_metaproperty]
theorem MP_10_P_84 : MP_10 P_84 :=
  MP_10_of_forall_isMulCommutative P_84 P_84_of_isMulCommutative

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000084`).

Degenerate, exactly as `MP_10_P_84` above: every commutative ring is duo, and
`Localization S` is commutative whenever `R` is, so `MP_9`'s hypothesis on `R` is never used.
See `DartLean.MP_9_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_9_P_84 : MP_9 P_84 :=
  MP_9_of_forall_isMulCommutative P_84 P_84_of_isMulCommutative

/-- **Arbitrary (not necessarily full) corners.**  DART-unrecorded
(`METAPROP_000007` has no record for `PROP_000084`).

The full-corner proof below never touches the fullness hypothesis, so it proves the
stronger `MP_7` verbatim; `MP_8_P_84` is now a specialization of it via `MP_8_of_MP_7`. -/
@[dart_metaproperty]
theorem MP_7_P_84 : MP_7 P_84 := by
  dsimp [MP_7, P_84, RingProperty.left]
  intro R _ e he h K
  refine ⟨fun {a} b ha ↦ ?_⟩
  have hmem : a.val * b.val ∈ Ideal.span ({a.val} : Set R) :=
    (h _).mul_mem_of_left _ (Ideal.subset_span rfl)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hmem
  rw [smul_eq_mul] at hc
  have key : Corner.embed he c * a = a * b := Corner.val_inj he (by
    rw [Corner.coe_mul, Corner.coe_embed, mul_assoc (e * c) e a.val, Corner.e_mul_coe he a,
      mul_assoc, hc, ← mul_assoc, Corner.e_mul_coe he a]
    exact (Corner.coe_mul he a b).symm)
  rw [← key]
  exact K.mul_mem_left _ ha

/-- **Full corners.**  DART-unrecorded (`METAPROP_000008` has no record for `PROP_000084`).

**Left duo passes to every corner.**  Let `K` be a left ideal of `eRe`, `a ∈ K` and `b : eRe`.
The left ideal `R · a.1` of `R` is two-sided by hypothesis, so `a.1 * b.1 = c * a.1` for some
`c : R`.  Multiplying by `e` on both sides and using `e * a.1 = a.1`, `a.1 * e = a.1` turns this
into `a.1 * b.1 = (e * c * e) * a.1`, and `e * c * e ∈ eRe`, so `a * b ∈ K` because `K` is a left
ideal of `eRe`.  (The fullness hypothesis is not used: the argument works for *every* idempotent, so the
stronger `MP_7` also holds for this property.) -/
@[dart_metaproperty]
theorem MP_8_P_84 : MP_8 P_84 := MP_8_of_MP_7 MP_7_P_84

/-! ### `MP_11`, `MP_15` — both free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated algebras) each conclude the
property for a **commutative** ring, so a property enjoyed by *every* commutative ring gets both
for free, with the hypothesis entirely unused.  Since the property (all one-sided ideals
two-sided: duo) holds for every commutative ring (`P_84_of_isMulCommutative`), this closes both
DART-unrecorded pairs.  `MP_13` is *not* free: the completion `NCAdicCompletion` of a
noncommutative ring need not be commutative, and in fact it fails for this property:
`not_MP_13_P_84` in `P_84/MetaRefutations.lean` (witness in `DartLean/Slop/Rings/R_100241/Def.lean`). -/

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000084`).  Degenerate, exactly as `MP_9_P_84`/`MP_10_P_84`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_84 : MP_11 P_84 :=
  MP_11_of_forall_isMulCommutative P_84 P_84_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000084`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_84 : MP_15 P_84 :=
  MP_15_of_forall_isMulCommutative P_84 P_84_of_isMulCommutative

/-! ### Products (`MP_5`, `MP_6`) -/

/-- **Being duo is an elementwise `∀∃` condition**: every left ideal of `R` is two-sided iff
`x * R ⊆ R * x` for every `x`, i.e. `∀ x r, ∃ s, x * r = s * x`.

`→` applies the hypothesis to the *principal* left ideal `R * x = Ideal.span {x}`; `←` needs no
ideal theory at all — `x * r` is rewritten as `s * x`, which lies in any left ideal containing
`x`.

This is what makes `P_84` behave like `P_94` (Ore) rather than like the ideal-lattice properties:
the witness `s` depends only on the *pair* `(x, r)`, so it can be chosen one coordinate at a time
in a product. -/
theorem P_84_iff (R : Type u) [Ring R] :
    P_84.left R ↔ ∀ x r : R, ∃ s : R, x * r = s * x := by
  constructor
  · intro h x r
    have hx : x ∈ Ideal.span ({x} : Set R) := Ideal.subset_span rfl
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp ((h (Ideal.span {x})).mul_mem_of_left r hx)
    exact ⟨s, by rw [← hs, smul_eq_mul]⟩
  · intro h I
    refine ⟨fun {a} b ha => ?_⟩
    obtain ⟨s, hs⟩ := h a b
    rw [hs]
    exact I.mul_mem_left s ha

/-- **Arbitrary products.**  DART-unrecorded (`METAPROP_000006` has no record for `PROP_000084`).

A one-sided ideal of an *infinite* product does **not** decompose coordinatewise, so the
ideal-lattice route (`PiIdeal.piIdealOrderIso`, which needs `Finite ι`) is unavailable here.  It is
not needed: by `P_84_iff` duo is the pairwise condition `∀ x r, ∃ s, x * r = s * x`, and given
tuples `x, r` one simply chooses `s i` in each factor and assembles — the resulting `s` satisfies
`x * r = s * x` because multiplication in `∏ R i` is coordinatewise.  Only `Classical.choice` is
used. -/
@[dart_metaproperty]
theorem MP_6_P_84 : MP_6.{u} P_84 := by
  dsimp [MP_6, RingProperty.left]
  intro ι _ R _ h
  refine (P_84_iff _).mpr fun x r => ?_
  choose s hs using fun i => (P_84_iff (R i)).mp (h i) (x i) (r i)
  exact ⟨s, funext fun i => hs i⟩

/-- **Finite products.**  DART-unrecorded (`METAPROP_000005` has no record for `PROP_000084`) —
immediate from the stronger `MP_6_P_84`. -/
@[dart_metaproperty]
theorem MP_5_P_84 : MP_5.{u} P_84 := MP_5_of_MP_6 MP_6_P_84

/-! ### Polynomial rings (`MP_12`) and power series rings (`MP_14`) — **BOTH REFUTED**

DART-unrecorded (neither `METAPROP_000012` nor `METAPROP_000014` has a record for `PROP_000084`).  **Both are false**, by an entirely elementary
computation; no literature is needed.

### `MP_12`: `R[X]` duo forces `R` commutative

By `P_84_iff`, duo is `∀ x r, ∃ s, x * r = s * x`.  Apply it in `R[X]` to `x = X - a` (`a ∈ R`)
and the constant `r = b`:

  `(X - a)·b = bX - ab`,  and  `s·(X - a) = s₁X² + (s₀ - s₁a)X - s₀a` for `s = s₀ + s₁X + ⋯`.

Comparing degrees forces `s` to be the constant `s₀ = b`, and then the degree-`0` term gives
`ba = ab`.  So **`R[X]` is duo iff `R` is commutative**.

*Witness:* any noncommutative **division ring** `D` — e.g. the real quaternions `ℍ`, DART's
`RING_000004`.  A division ring is duo because its only left ideals are `0` and `D`, both
two-sided; `ℍ[X]` is not duo since `ℍ` is not commutative.

### `MP_14`: the quaternions are *not* enough, but a square-zero thickening is

The division-ring witness **fails** for power series: `D⟦X⟧` is a local ring whose nonzero
elements are all `u·Xⁿ` with `u` a unit, so its left ideals are exactly `0` and the `(Xⁿ)`, all
two-sided (`X` is central).  **`D⟦X⟧` is duo for every division ring `D`.**  The `MP_14` question
is genuinely different from `MP_12` here.

Redo the computation in `R⟦X⟧` with `f = a + X`, `g = b` constant, `h = Σ hₙXⁿ`:

  `h·(a + X) = h₀a + (h₁a + h₀)X + (h₂a + h₁)X² + ⋯`,   `f·g = ab + bX`.

so `h₀a = ab`, `h₁a + h₀ = b`, and `h_{n+1}a + hₙ = 0` for `n ≥ 1`.  The tail recursion gives
`hₙ = h_{n+2}a²` for every `n ≥ 1`, so **if `a² = 0` then `hₙ = 0` for all `n ≥ 1`**, whence
`h₀ = b` and the first equation collapses to `ab = ba`.  Conclusion: if `R⟦X⟧` is duo then every
square-zero element of `R` is central.

*Witness:* `R := ℍ[t]/(t²)` — the **dual numbers over the real quaternions**, `R = ℍ ⊕ ℍt` with
`t` central and `t² = 0`.

* `R` **is duo**: `t·ℍ` is nilpotent, so any element with invertible `ℍ`-part is a unit of `R`;
  hence a proper left ideal lies inside `ℍt`, which is simple as a left `R`-module (`R` acts
  through `ℍ`).  The left ideals are exactly `0`, `ℍt`, `R`, and all three are two-sided
  (`t` is central).
* `R⟦X⟧` **is not duo**: take `a = it`, `b = j`.  Then `a² = (it)² = i²t² = 0`, and
  `ab = ijt = kt` while `ba = jit = -kt`, which differ since `R` has characteristic `0`.

`¬ MP_12 P_84` is derived by the closure; formalized as `not_MP_14_P_84` (`P_84/MetaRefutations.lean`, engine
`DartLean/Slop/RingProperties/P_84/DuoSquareZeroCentral.lean`), with the witness `R_110 = k[x; σ]/(x²)` (as
`(Dual k)ᵐᵒᵖ`, left duo by `SkewSquareZero.op_dual_duo`) in place of `ℍ[t]/(t²)`: `x` is
square-zero and `x·c = σ(c)·x ≠ c·x` for `c ∉ σ(k)`.  The same coefficient recursion also handles
`R[X]`, so one witness serves both cells.

Note the contrast with `P_96` (quasi-duo), where `MP_12` is refuted by the *same* quaternion
witness but `MP_14` is **true** — see `MP_14_P_96`.  The difference is that quasi-duo only sees
maximal left ideals, and every maximal left ideal of `R⟦X⟧` contains `X ∈ J(R⟦X⟧)`, hence comes
from `R`; duo sees *all* left ideals, and the ones generated by `a + X` with `a` square-zero are
exactly the ones that escape. -/

section MP16

local notation "X" => FreeRing.of

open scoped Classical in
/-- **Equational class** (`MP_16`): `P_84` is the class of nontrivial rings satisfying one
equation system (variables numbered in order of quantification, `X 0` outermost). -/
@[dart_metaproperty]
theorem MP_16_P_84 : MP_16 P_84 := by
  refine ⟨{.all (.all (.ex (.eqs {X 0 * X 1 - X 2 * X 0})))}, fun {R} _ _ ↦ ?_⟩
  have key : P_84.left R ↔ ∀ a r : R, ∃ s, a * r = s * a := by
    change (∀ I : Ideal R, I.IsTwoSided) ↔ _
    refine ⟨fun h a r ↦ ?_, fun h I ↦ ⟨fun {x} r hx ↦ ?_⟩⟩
    · obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp
        ((h (Ideal.span {a})).mul_mem_of_left r (Ideal.mem_span_singleton_self a))
      exact ⟨s, hs.symm⟩
    · obtain ⟨s, hs⟩ := h x r
      rw [hs]
      exact I.mul_mem_left s hx
  simpa [EquationSystem.Realize, Fin.snoc, sub_eq_zero] using key

end MP16

end DartLean
