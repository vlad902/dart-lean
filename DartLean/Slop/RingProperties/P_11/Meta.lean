module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_11.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_11` (semiprime)

DART records exactly `MP_1` (Morita invariance), `MP_2` (matrix stability) and `MP_8` (the full
corner `eRe`) for `PROP_000011`. `MP_2` and `MP_8` are both proved here directly and
independently — `MP_8` in the stronger, unconditional form `MP_7` (the corner `eRe` for an
*arbitrary* idempotent, full or not, including `e = 0`) — and `MP_1` follows from the two of them
via `DartLean.Morita`'s `MP_1_of_MP_2_and_MP_8`, which is exactly Lam's own route: *"…primeness,
semiprimeness, etc. can be shown to be Morita invariant properties via (18.35)"* (Lam, *Lectures on
Modules and Rings*, GTM 189, §18, p. 482). -/

/-- **Matrix rings.** Direct, no Morita theory: `Mₙ(R)` is semiprime whenever `R` is (Lam, *A First
Course in Noncommutative Rings*, GTM 131, (10.20)).

Given `A : Mₙ(R)` with `A * C * A = 0` for every `C`, fix an entry index `(i, j)` and feed in the
single-entry matrices `C = single j i r`: since `(A * single j i r * A) i j = A i j * r * A i j`,
semiprimeness of `R` applied to `A i j` gives `A i j = 0`. -/
@[dart_metaproperty]
theorem MP_2_P_11 : MP_2 P_11 := by
  dsimp [MP_2, P_11, RingProperty.left]
  intro R _ n _ hR A hA
  refine Matrix.ext fun i j => ?_
  rw [Matrix.zero_apply]
  refine hR (A i j) fun r => ?_
  have h0 : (A * Matrix.single j i r * A) i j = 0 := by
    rw [hA (Matrix.single j i r)]; rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single i] at h0
  · rwa [Matrix.mul_single_apply_same] at h0
  · intro b _ hb
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hb, zero_mul]
  · intro hk
    exact absurd (Finset.mem_univ i) hk

/-- **The corner `eRe` for an arbitrary idempotent.** No fullness hypothesis is needed. Given
`a : eRe` with `∀ s ∈ eRe, a * s * a = 0`, we get `a.1 * r * a.1 = 0` for *every* `r : R` (not just
`r ∈ eRe`) by writing `a.1 * r * a.1 = a.1 * (e * r * e) * a.1` (using `a.1 * e = a.1`,
`e * a.1 = a.1`, the Peirce identities for elements of the corner) and recognizing `e * r * e` as
the value of `Corner.proj idem r ∈ eRe`. Semiprimeness of `R` then forces `a.1 = 0`.

The degenerate case `e = 0` is not an obstruction: the corner is then the zero ring (`a = 0`
always), so the predicate holds vacuously.

DART records only `METAPROP_000008` (the full-idempotent case) for `PROP_000011`; this is the
stronger, unconditional statement. -/
@[dart_metaproperty]
theorem MP_7_P_11 : MP_7 P_11 := by
  dsimp [MP_7, P_11, RingProperty.left]
  intro R _ e idem hR a hab
  have key : ∀ r : R, a.val * r * a.val = 0 := by
    intro r
    have hcoe : (a * Corner.proj idem r * a : idem.Corner).val
        = a.val * (Corner.proj idem r).val * a.val := rfl
    have h0 : (a * Corner.proj idem r * a : idem.Corner).val = 0 := by
      rw [hab (Corner.proj idem r)];
      norm_cast
    rw [hcoe, Corner.proj_val] at h0
    rwa [show a.val * (e * r * e) * a.val = a.val * e * r * (e * a.val) by noncomm_ring,
      Corner.val_mul idem a, Corner.mul_val idem a] at h0
  exact Subtype.ext (hR a.val key)

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_11` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is simply not needed. -/
@[dart_metaproperty]
theorem MP_8_P_11 : MP_8 P_11 := MP_8_of_MP_7 MP_7_P_11

/-- **Morita invariance.** Free from `MP_2_P_11`/`MP_8_P_11` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam's Theorem 18.33: every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_11 : MP_1 P_11 := MP_1_of_MP_2_and_MP_8 MP_2_P_11 MP_8_P_11

/-- **The center.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000011`).

**The center of a semiprime ring is reduced**, hence semiprime.  Given central `a` with
`a * r * a = 0` for every *central* `r`, taking `r = 1` gives `a * a = 0`; centrality upgrades this
to `a * r * a = r * (a * a) = 0` for **every** `r : R`, so semiprimeness of `R` forces `a = 0`. -/
@[dart_metaproperty]
theorem MP_10_P_11 : MP_10 P_11 := by
  dsimp [MP_10, P_11, RingProperty.left]
  intro R _ h a ha
  have ha0 : (a : R) * (a : R) = 0 := by
    have := congrArg Subtype.val (ha 1)
    simpa using this
  have hcen : ∀ r : R, r * (a : R) = (a : R) * r := fun r ↦ Subring.mem_center_iff.mp a.property r
  have key : ∀ r : R, (a : R) * r * (a : R) = 0 := fun r ↦ by
    rw [← hcen r, mul_assoc, ha0, mul_zero]
  exact Subtype.ext (by simpa using h (a : R) key)

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000011`).

For a *commutative* ring `P_11`'s predicate (`∀ a, (∀ r, a * r * a = 0) → a = 0`) collapses to
"`a² = 0 → a = 0`", i.e. to reducedness, and reducedness localizes by clearing denominators.
The proof below does the clearing by hand rather than routing through `IsReduced`, so that no
induction on the nilpotency degree is needed: if `z = a/s` satisfies `z * 1 * z = 0` then some
`c ∈ S` kills `a²`, hence `(c*a) * r * (c*a) = r * c * (c * a²) = 0` for every `r`, so `c*a = 0`
by `P_11 R` and `z = 0` by `IsLocalization.mk'_eq_zero_iff`.
Lam, *A First Course in Noncommutative Rings*, GTM 131, §10. -/
@[dart_metaproperty]
theorem MP_9_P_11 : MP_9 P_11 := by
  dsimp [MP_9, P_11, RingProperty.left]
  intro R _ S _ h z hz
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq S z
  have hsq : IsLocalization.mk' (Localization S) (a * a) (s * s) = 0 := by
    rw [IsLocalization.mk'_mul]
    simpa using hz 1
  obtain ⟨c, hc⟩ := (IsLocalization.mk'_eq_zero_iff (M := S) (a * a) (s * s)).mp hsq
  have hca : (c : R) * a = 0 := by
    refine h ((c : R) * a) fun r ↦ ?_
    calc (c : R) * a * r * ((c : R) * a) = r * (c : R) * ((c : R) * (a * a)) := by ring
      _ = 0 := by rw [hc, mul_zero]
  exact (IsLocalization.mk'_eq_zero_iff (M := S) a s).mpr ⟨c, hca⟩

/-! ## `MP_15` (finitely generated algebras) is **FALSE** for `P_11` — derived by the closure

DART-unrecorded (`METAPROP_000015` has no record for `PROP_000011`).

**Rule I.** `MP_15` is *strictly stronger* than `MP_12` and `MP_4` restricted to commutative
rings: both `R[X]` and every quotient `R ⧸ I` are finite-type `R`-algebras (and `MP_15`, unlike
`MP_4`, has no properness hypothesis on `I`). So any **commutative** counterexample to either
metaproperty is automatically a counterexample to `MP_15`.  DART records `METAPROP_000004` (quotients) **false** for
`PROP_000011`, with a commutative witness available.

**Witness: `k` any field, `A = k[x] ⧸ (x²)`.**  `A` is a finite-type `k`-algebra, `k` is semiprime
(it is a domain), but `a = x̄` satisfies `a * r * a = r * x̄ ² = 0` for every `r : A` while
`a ≠ 0`, which is exactly the failure of `P_11`'s predicate.  (For commutative rings semiprime =
reduced, so this is the same witness as `P_10`.)

Generic machinery: `DartLean/Slop/Framework/FiniteTypeMetaProperty.lean` (`not_MP_15_of_polynomial`,
`not_MP_15_of_quotient`, `not_MP_15_of_fails_on_subsingleton`). -/

/-- **Semiprimeness is a local property** (for commutative rings).  DART-unrecorded
(`METAPROP_000011` has no record for `PROP_000011`).

For a commutative ring `P_11`'s predicate collapses to "`a² = 0 → a = 0`", i.e. to reducedness
(`MP_11_P_10`); the point is that this is an *elementwise vanishing* statement, and vanishing may
be checked stalkwise (`eq_zero_of_localization_atPrime_maximal`,
`DartLean/Slop/Framework/LocalMetaProperty.lean`).

Concretely: if `a * r * a = 0` for every `r : R`, then `a * a = 0` (take `r = 1`), so in each
`R_𝔪` the image `a/1` satisfies `(a/1) * s * (a/1) = s * ((a*a)/1) = 0` for every `s`.  The
hypothesis at `𝔪` then gives `a/1 = 0`, for every maximal `𝔪`, hence `a = 0`.

Bourbaki, *Commutative Algebra* II §2 (the reduced/`Spec`-local statement). -/
@[dart_metaproperty]
theorem MP_11_P_11 : MP_11 P_11 :=
  MP_11_of_maximal P_11 fun {R} _ H a ha => by
    refine eq_zero_of_localization_atPrime_maximal ?_
    intro 𝔪 h𝔪
    refine @H 𝔪 h𝔪 (algebraMap R (Localization.AtPrime 𝔪) a) fun s => ?_
    have ha2 : a * a = 0 := by simpa using ha 1
    have hrw : algebraMap R (Localization.AtPrime 𝔪) a * s *
        algebraMap R (Localization.AtPrime 𝔪) a
        = s * algebraMap R (Localization.AtPrime 𝔪) (a * a) := by
      rw [map_mul]; ring
    rw [hrw, ha2, map_zero, mul_zero]

universe u

/-! ## Products (`MP_5`/`MP_6`) — **TRUE, and true for arbitrary products**

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000011`). -/

/-- **An arbitrary product of semiprime rings is semiprime.**

`P_11`'s predicate `∀ a, (∀ r, a * r * a = 0) → a = 0` is *coordinate-isolating*: feeding the
hypothesis the single-coordinate element `r = Pi.single i rᵢ` kills every coordinate but `i`,
leaving exactly `aᵢ * rᵢ * aᵢ = 0` there.  So semiprimeness of the factor `Rᵢ` gives `aᵢ = 0`, one
coordinate at a time — no finiteness, no uniform bound, not even `Classical.choice` (the
conclusion `a = 0` is proved pointwise rather than assembled from chosen witnesses). -/
@[dart_metaproperty]
theorem MP_6_P_11 : MP_6.{u} P_11 := by
  classical
  dsimp [MP_6, P_11, RingProperty.left]
  intro ι _ R _ h a ha
  funext i
  refine h i (a i) fun r => ?_
  have := congrFun (ha (Pi.single i r)) i
  simpa using this

/-- **Finite products.**  The special case of `MP_6_P_11` via the generic bridge `MP_5_of_MP_6`. -/
@[dart_metaproperty]
theorem MP_5_P_11 : MP_5.{u} P_11 := MP_5_of_MP_6 MP_6_P_11


/-! ### Polynomial rings (`MP_12`) and power series rings (`MP_14`) — both **TRUE**

DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` have no record for `PROP_000011`).

Exactly the `f = g` case of the `P_9` argument (see `P_9/Meta.lean`): if `f R[X] f = 0` then
`lc f * r * lc f = 0` for every `r ∈ R`, so semiprimeness of `R` kills `lc f`, hence `f`.  For
power series the same computation is read at the order instead of the degree.  Lam, *A First
Course in Noncommutative Rings*, 2nd ed., §10.  (This is the elementary half of the classical
`R[X]` semiprime ⟺ `R` semiprime; the converse is equally easy but is not what `MP_12` asks.)

Engine: `DartLean/Slop/Polynomial/PolynomialPowerSeriesPrime.lean`
(`semiprime_polynomial`, `semiprime_powerSeries`). -/

/-- **Polynomial rings.**  `R[X]` is semiprime whenever `R` is. -/
@[dart_metaproperty]
theorem MP_12_P_11 : MP_12 P_11 := by
  dsimp [MP_12, P_11, RingProperty.left]
  intro R _ h
  exact semiprime_polynomial h

/-- **Power series rings.**  `R⟦X⟧` is semiprime whenever `R` is. -/
@[dart_metaproperty]
theorem MP_14_P_11 : MP_14 P_11 := by
  dsimp [MP_14, P_11, RingProperty.left]
  intro R _ h
  exact semiprime_powerSeries h

end DartLean
