module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_42.Def
public import DartLean.Slop.Regular.StablyFinite
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Framework.FiniteTypeMetaProperty

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_42` (stably finite)

DART records `PROP_000042` as having `MP_2` (matrix rings), `MP_3` (subrings), `MP_5`/`MP_6`
(finite/arbitrary products), `MP_10` (centers), `MP_12` (polynomial rings), and `MP_14` (power
series rings). The center case follows from `MP_3` via `MP_10_of_MP_3`. DART refutes `MP_4`
(quotients) using `RR_16`, the surjection from `R_165` to `R_119`. `PROP_000042` has no
recorded `METAPROP_000001` (Morita invariance), so `MP_2` needs a direct argument rather than the
generic `MP_2_of_MP_1` bridge.

`MP_2` is a one-line application of Mathlib's own `Matrix I I R` instance
(`Mathlib/Data/Matrix/Composition.lean`). `MP_6` needs Mathlib's "Pi of Dedekind-finite monoids is
Dedekind-finite" instance (`Mathlib/Algebra/Group/Pi/Basic.lean`) combined with Mathlib's `Matrix.piRingEquiv` (`Mₙ(∀ i, Rᵢ) ≃+* ∀ i, Mₙ(Rᵢ)`).
`MP_14` is the real content: it is a formalization of Montgomery's theorem (S. Montgomery, *Von
Neumann finiteness of tensor products of algebras*, Comm. Algebra 11 (1983), 595–610, Thm 0.4) that
a power series ring over a stably finite ring is stably finite — proved in
`DartLean/Slop/Regular/StablyFinite.lean` (`isStablyFiniteRing_powerSeries`), following the elementary
"idempotent with constant term `1`" argument reproduced at arXiv:2505.21030. `MP_12` is then a free
corollary of `MP_14` via the injective coercion `R[X] ↪ R⟦X⟧`
(`Polynomial.coeToPowerSeries.ringHom`/`Polynomial.coe_injective`) and
`IsStablyFiniteRing.of_injective`. -/

/-- **Matrix rings.** Direct: `Matrix (Fin n) (Fin n) R` is stably finite whenever `R` is, for any
index type with `DecidableEq`/`Fintype` (Mathlib's own instance in
`Mathlib/Data/Matrix/Composition.lean`, applied with `I := Fin n`) — no Morita bridge is available
since DART does not record `METAPROP_000001` for `PROP_000042`. -/
@[dart_metaproperty]
theorem MP_2_P_42 : MP_2 P_42 := by
  dsimp [MP_2, P_42, RingProperty.left]
  intro R _ n hn h
  infer_instance

/-- **Arbitrary products.** `Matrix.piRingEquiv : Matrix (Fin n) (Fin n) (∀ i, R i) ≃+*
∀ i, Matrix (Fin n) (Fin n) (R i)` transports `IsDedekindFiniteMonoid` (via
`MulEquivClass.isDedekindFiniteMonoid_iff`) from the Pi-type target, which is Dedekind finite by
Mathlib's Pi instance (`Mathlib/Algebra/Group/Pi/Basic.lean`) since each factor
`Matrix (Fin n) (Fin n) (R i)` is (from `IsStablyFiniteRing (R i)`), for every `n`. -/
@[dart_metaproperty]
theorem MP_6_P_42 : MP_6 P_42 := by
  dsimp [MP_6, P_42, RingProperty.left]
  intro ι _ R _ hR
  refine ⟨fun n => ?_⟩
  have : ∀ i, IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) (R i)) :=
    fun i => (hR i).isDedekindFiniteMonoid n
  exact (MulEquivClass.isDedekindFiniteMonoid_iff
    (Matrix.piRingEquiv (β := R) (n := Fin n))).mpr inferInstance

/-- **Power series rings.** Montgomery's theorem, formalized in
`DartLean/Slop/Regular/StablyFinite.lean`'s `isStablyFiniteRing_powerSeries` (see the file docstring
there for the proof sketch and citation). -/
@[dart_metaproperty]
theorem MP_14_P_42 : MP_14 P_42 := by
  dsimp [MP_14, P_42, RingProperty.left]
  intro R _ h
  exact isStablyFiniteRing_powerSeries

/-! ## `MP_7`/`MP_8`: corners

**DART-unrecorded (`METAPROP_000007`/`METAPROP_000008` have no record for `PROP_000042`).**

Stable finiteness passes to **every** corner `eRe`, full idempotent or not — so `MP_7` holds, and
`MP_8` is free from it (`MP_8_of_MP_7`).  Classical: stable finiteness is Morita invariant
(Goodearl, *von Neumann Regular Rings*, 2nd ed., Ch. 5; Lam, *Lectures on Modules and Rings*,
GTM 189, §1B and Exercise 1.18 — direct finiteness alone is *not* Morita invariant, which is
exactly why `PROP_000042` exists next to it).

Two ingredients, both new in `DartLean/Slop/Matrix/CornerMorita.lean`:

* `Corner.isDedekindFiniteMonoid` — a corner of a **directly** finite ring is directly finite.
  Fullness is not used: from `ab = e` in `eRe` one gets `(a + (1-e))(b + (1-e)) = 1` in `R`
  (because `a(1-e) = (1-e)b = 0` and `(1-e)² = 1-e`), reverses it in `R`, and reads `ba = e` off
  the same expansion.
* `Corner.matrixDiagCornerEquiv : Mₙ(eRe) ≃+* diag(e)·Mₙ(R)·diag(e)` — matrices over the corner
  ring are the corner of the matrix ring at the diagonal idempotent.

So `Mₙ(eRe)` is a corner of `Mₙ(R)`, which is directly finite because `R` is stably finite;
quantifying over `n` gives `IsStablyFiniteRing (eRe)`. -/

/-- **`MP_7` for `PROP_000042` (stably finite)** — DART-unrecorded.  A corner of
a stably finite ring is stably finite, for *any* idempotent. -/
@[dart_metaproperty]
theorem MP_7_P_42 : MP_7 P_42 := by
  dsimp [MP_7, P_42, RingProperty.left]
  intro R _ e he h
  refine ⟨fun n => ?_⟩
  have : IsDedekindFiniteMonoid (Matrix (Fin n) (Fin n) R) := h.isDedekindFiniteMonoid n
  have : IsDedekindFiniteMonoid (Corner.diagonalIdem he n).Corner :=
    Corner.isDedekindFiniteMonoid (Corner.diagonalIdem he n)
  exact (MulEquivClass.isDedekindFiniteMonoid_iff (Corner.matrixDiagCornerEquiv he n)).mpr
    inferInstance

/-! ### Localizations (`MP_9`) -/

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000042`).

Degenerate but real: `MP_9` only ever evaluates a property on *commutative* rings, and every
commutative ring is stably finite — Mathlib's `instIsStablyFiniteRingOfCommSemiring`, i.e. the
determinant argument (`A * B = 1` forces `det A * det B = 1`, so `det A` is a unit and `A` is
invertible).  The hypothesis on `R` is unused.  This is the "commutative shadow" test in
its most degenerate form: the shadow of "stably finite" is "all commutative rings". -/
@[dart_metaproperty]
theorem MP_9_P_42 : MP_9 P_42 := by
  dsimp [MP_9, P_42, RingProperty.left]
  intro R _ S _ _
  exact (inferInstance : IsStablyFiniteRing (Localization S))

/-! ### `MP_11`, `MP_15` — free from commutativity

`MP_11` (descent from the stalks) and `MP_15` (finitely generated
algebras) each conclude the property for a **commutative** ring, so a property enjoyed by *every*
commutative ring gets both for free, with the hypothesis entirely unused.  Since
stable finiteness holds for every commutative ring (P_42_of_isMulCommutative), this closes
both DART-unrecorded pairs at once.  (`MP_13` is **false**: the noncommutative `I`-adic
completion is not commutative; see `not_MP_13_P_42` in `MetaRefutations.lean`.)

Every commutative ring is stably finite by the determinant argument (`A * B = 1` forces
`det A * det B = 1`, so `det A` is a unit and `A` is invertible) — Mathlib's
`instIsStablyFiniteRingOfCommSemiring`. -/

/-- Every commutative ring is stably finite (Mathlib's `instIsStablyFiniteRingOfCommSemiring`). -/
theorem P_42_of_isMulCommutative (R : Type u) [Ring R] (hc : IsMulCommutative R) :
    P_42 R := by
  let _ : CommRing R := IsMulCommutative.instCommRing
  exact (inferInstance : IsStablyFiniteRing R)

/-- **Descent from the localizations at primes.**  DART-unrecorded (`METAPROP_000011` has no record
for `PROP_000042`).  Degenerate, exactly as `MP_9_P_42`:
`MP_11`'s conclusion is about a `CommRing`, and every commutative ring has the property.
See `DartLean.MP_11_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_11_P_42 : MP_11 P_42 :=
  MP_11_of_forall_isMulCommutative P_42 P_42_of_isMulCommutative

/-- **Finitely generated algebras.**  DART-unrecorded (`METAPROP_000015` has no record for
`PROP_000042`).  `MP_15` is `commutative_only` and its conclusion is
about a `CommRing A`, so the hypothesis on `R` is unused.
See `DartLean.MP_15_of_forall_isMulCommutative`. -/
@[dart_metaproperty]
theorem MP_15_P_42 : MP_15 P_42 :=
  MP_15_of_forall_isMulCommutative P_42 P_42_of_isMulCommutative

/-! ### Subrings (`MP_3`) — **TRUE**, and quotients (`MP_4`) — **FALSE** -/

/-- **Subrings** (`MP_3`). DART cites Lam, *Lectures on Modules and Rings*, Proposition 1.9.

Free: Mathlib's `IsStablyFiniteRing` is inherited by
every subsemiring (the low-priority `SubsemiringClass` instance in `Mathlib/Data/Matrix/Mul.lean`,
itself an instance of `IsStablyFiniteRing.of_injective` along `S ↪ R`), and a `Subring R` is one.
Concretely: `Mₙ(S) ↪ Mₙ(R)` entrywise, and `A B = 1` in `Mₙ(S)` is the same equation in `Mₙ(R)`,
where it reverses. -/
@[dart_metaproperty]
theorem MP_3_P_42 : MP_3 P_42 := by
  dsimp [MP_3, P_42, RingProperty.left]
  intro R _ S h
  have := h
  infer_instance

end DartLean
