module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_10.Def
public import DartLean.Slop.Polynomial.ReducedPolynomial
public import Mathlib.RingTheory.LocalProperties.Reduced
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_10` (reduced)

DART records `PROP_000010` as having `MP_3` (subrings), `MP_5`/`MP_6` (finite/arbitrary products,
the former via the `MP_5_of_MP_6` bridge), `MP_7`/`MP_8` (corner `eRe`, the latter via the
`MP_8_of_MP_7` bridge — DART only records the full-idempotent case, but the argument never needs
fullness), `MP_10` (center, via the `MP_10_of_MP_3` bridge), and `MP_12` (polynomial rings).

`IsReduced` (Mathlib's `Mathlib.RingTheory.Nilpotent.Defs`) already carries essentially all the
infrastructure needed here for a *general* (not-necessarily-commutative) `Ring`: `isReduced_of_injective`
(pullback along an injective `MonoidWithZeroHomClass` map) gives `MP_3` for free, and the raw `Pi`
instance `IsReduced (∀ i, R i)` is stated for an *arbitrary* index type with no `CommRing` or
`Finite` hypothesis, giving `MP_6` (hence `MP_5`) directly. `MP_12` needed one new lemma: Mathlib
has no `IsReduced (Polynomial R)` instance at all, and its `Polynomial.isNilpotent_iff` route to
the statement is `CommRing`-only. `DartLean.isReduced_polynomial`
(`DartLean/Slop/Polynomial/ReducedPolynomial.lean`) proves it over an arbitrary `Semiring` by peeling off the
central variable `X`. -/

/-- **Subrings.** A free pullback of `isReduced_of_injective` along the (injective) subring
inclusion `S.subtype`. -/
@[dart_metaproperty]
theorem MP_3_P_10 : MP_3 P_10 := by
  dsimp [MP_3, P_10, RingProperty.left]
  intro R _ S hR
  have := hR
  exact isReduced_of_injective S.subtype S.subtype_injective

/-- **Arbitrary products.** Mathlib's `Pi` instance for `IsReduced` needs no `CommRing` and no
finiteness of the index type: a single witness exponent `n` with `a ^ n = 0` in the product is,
componentwise, the same witness for every factor. -/
@[dart_metaproperty]
theorem MP_6_P_10 : MP_6 P_10 := by
  dsimp [MP_6, P_10, RingProperty.left]
  intro ι _ R _ hR
  have : ∀ i, IsReduced (R i) := hR
  infer_instance

/-- **Finite products.** A free specialization of `MP_6_P_10` via the generic `MP_5_of_MP_6`
bridge. -/
@[dart_metaproperty]
theorem MP_5_P_10 : MP_5 P_10 := MP_5_of_MP_6 MP_6_P_10

/-- **The corner `eRe` for an arbitrary idempotent.** Uses the `k = 2` reformulation of
`IsReduced` (`isReduced_iff_pow_one_lt`) to avoid any induction on the nilpotency exponent: for
`q : eRe`, `(q * q).1 = q.1 * q.1` is definitional (`MulMemClass.coe_mul`), so `q ^ 2 = 0` in the
corner transfers directly to `q.1 ^ 2 = 0` in `R`, and `R` reduced (in the `k = 2` form) gives
`q.1 = 0`, hence `q = 0`. No fullness hypothesis on `e` is used, and the degenerate case `e = 0` is
not an obstruction (the corner is then the zero ring). DART records only `METAPROP_000008` (the
full-idempotent case) for `PROP_000010`; this is the stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_10 : MP_7 P_10 := by
  dsimp [MP_7, P_10, RingProperty.left]
  intro R _ e idem hR
  rw [isReduced_iff_pow_one_lt 2 one_lt_two] at hR ⊢
  intro q hq
  refine Subtype.ext (hR q.val ?_)
  rw [pow_two]
  have hcoe : (q * q).val = q.val * q.val := rfl
  have := congrArg Subtype.val hq
  rwa [pow_two, hcoe] at this

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_10` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_10 : MP_8 P_10 := MP_8_of_MP_7 MP_7_P_10

/-- **The center.** A free specialization of `MP_3_P_10` via the generic `MP_10_of_MP_3` bridge:
the center is itself a subring. -/
@[dart_metaproperty]
theorem MP_10_P_10 : MP_10 P_10 := MP_10_of_MP_3 MP_3_P_10

/-- **Polynomial rings.** `DartLean.isReduced_polynomial`: reducedness passes to `R[X]` for an
arbitrary (possibly noncommutative) semiring, because `X` is central and so a square-zero
polynomial can be stripped of one degree at a time. No Armendariz theory is needed — that is
required for the strictly stronger cross-coefficient vanishing, not for reducedness. -/
@[dart_metaproperty]
theorem MP_12_P_10 : MP_12 P_10 := by
  dsimp [MP_12, P_10, RingProperty.left]
  intro R _ hR
  have := hR
  exact isReduced_polynomial R

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000010`).

Free: Mathlib already registers `IsReduced (Localization M)` as an instance for a reduced
commutative `R` (`isReduced_localizationPreserves`,
`Mathlib/RingTheory/LocalProperties/Reduced.lean`) — a nilpotent `a/s` has `aⁿ` killed by some
`c ∈ S`, and then `(c*a)ⁿ = 0` in the reduced ring `R` forces `c*a = 0`, i.e. `a/s = 0`.
The zero ring is reduced, so no `Nontrivial (Localization S)` is used. -/
@[dart_metaproperty]
theorem MP_9_P_10 : MP_9 P_10 := by
  dsimp [MP_9, P_10, RingProperty.left]
  intro R _ S _ h
  have := h
  infer_instance

/-- **Reducedness is a local property.**  DART-unrecorded (`METAPROP_000011` has no record for
`PROP_000010`).

Mathlib has exactly this statement as `isReduced_ofLocalizationMaximal`
(`OfLocalizationMaximal (fun R _ ↦ IsReduced R)`): if `x` is nilpotent then its image in every
`R_𝔪` is nilpotent, hence zero, hence `x = 0` by `Ideal.mem_of_localization_maximal` at `⊥`.
`MP_11_of_maximal` (`DartLean/Slop/Framework/LocalMetaProperty.lean`) supplies the "maximal ⊆ prime" step,
`MP_11` hypothesizing all *primes*.

Bourbaki, *Commutative Algebra* II §2 (reducedness is checked on stalks). -/
@[dart_metaproperty]
theorem MP_11_P_10 : MP_11 P_10 :=
  MP_11_of_maximal P_10 fun {R} _ H =>
    isReduced_ofLocalizationMaximal R fun J hJ => @H J hJ

/-! ## Power series rings (`MP_14`) — **TRUE**

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000010`).

The power-series mirror of `MP_12_P_10`, and it needs *no* commutativity either — the standard
"lowest coefficient" argument.  It suffices to kill squares (`isReduced_iff_pow_one_lt 2`).  If
`f * f = 0`, prove `coeff n f = 0` by strong induction on `n`: assuming `coeff i f = 0` for every
`i < n`, the bottom-coefficient rule
(`DartLean.powerSeries_coeff_mul_of_lt_eq_zero`, `DartLean/Slop/Polynomial/PolynomialPowerSeriesPrime.lean`)
gives `coeff (n + n) (f * f) = coeff n f * coeff n f`, so `(coeff n f) ^ 2 = 0` and reducedness of
`R` finishes.

Note this is *much* weaker than the classical statement that a reduced ring is
power-serieswise Armendariz (which is false in general — see `P_155/Meta.lean`); only the
diagonal coefficient is used. -/

open PowerSeries in
/-- **Reducedness passes to power series rings**, with no commutativity hypothesis on `R`
(and over an arbitrary `Semiring`).  Compare `DartLean.isReduced_polynomial`. -/
theorem isReduced_powerSeries (R : Type*) [Semiring R] [IsReduced R] : IsReduced R⟦X⟧ := by
  rw [isReduced_iff_pow_one_lt 2 one_lt_two]
  intro f hf
  rw [pow_two] at hf
  refine PowerSeries.ext fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hlt : ∀ i < n, coeff i f = 0 := fun i hi => ih i hi
    have hdiag : coeff n f * coeff n f = 0 := by
      rw [← powerSeries_coeff_mul_of_lt_eq_zero hlt hlt, hf, map_zero]
    refine (isReduced_iff_pow_one_lt 2 one_lt_two).mp inferInstance _ ?_
    rw [pow_two, hdiag]

/-- **Power series rings over a reduced ring are reduced.** -/
@[dart_metaproperty]
theorem MP_14_P_10 : MP_14 P_10 := by
  dsimp [MP_14, P_10, RingProperty.left]
  intro R _ hR
  have := hR
  exact isReduced_powerSeries R

end DartLean
