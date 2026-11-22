module

public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Polynomial.NoetherianPolynomial
public import DartLean.Slop.PowerSeries.NoetherianPowerSeries
public import Mathlib.RingTheory.Localization.Submodule
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_64` (Noetherian rings)

DART records `MP_1` (Morita invariance, via the generic `MP_1_of_MP_2_and_MP_8` bridge in
`DartLean/Slop/Matrix/Morita.lean`), `MP_2` (matrix rings, proved *directly* — see below), `MP_4`
(quotients), `MP_5` (finite products), `MP_8` (full-idempotent corner, via the generic
`MP_8_of_MP_7` bridge from the stronger unconditional `MP_7`, `Corner.isNoetherianRing` in
`DartLean/Slop/Matrix/Corner.lean`), `MP_9` (localization of a
commutative Noetherian ring), `MP_12` (polynomial rings, the noncommutative Hilbert basis theorem,
`DartLean/Slop/Polynomial/NoetherianPolynomial.lean`), and `MP_14` (power series rings, the noncommutative
power-series Hilbert basis theorem, `DartLean/Slop/PowerSeries/NoetherianPowerSeries.lean`).

* `MP_2_P_64` is independent of `MP_1_P_64` (not `MP_2_of_MP_1 MP_1_P_64`): mathlib's `IsNoetherianRing (Matrix n n R)` instance settles
  it outright, and `MP_1_P_64` is then derived *from* it together with `MP_8_P_64`.
* `MP_4_P_64` needs no properness of the ideal at all (`isNoetherianRing_of_surjective` applies to
  any surjective ring hom), matching what `MP_4`'s hypothesis (`I ≠ ⊤`) already allows — the same
  free-upgrade pattern as `P_47`'s `MP_4_P_47`.
* `MP_7_P_64`/`MP_8_P_64`: mathlib has no theory relating corner rings to Noetherian-ness at all.
  `Corner.isNoetherianRing` (new, in `DartLean/Slop/Matrix/Corner.lean`) proves the classical fact
  directly via a new reusable piece of corner-ring infrastructure, `Corner.toIdealOrderEmbedding`:
  `K ↦ toIdeal he K` is an order embedding `Ideal he.Corner ↪o Ideal R` for *any* idempotent `e`
  (no fullness needed), so well-foundedness of `>` on `Ideal R` pulls back to `Ideal he.Corner`.
  DART only records the full-idempotent case (`MP_8`); this file proves the strictly stronger
  unconditional `MP_7` and gets `MP_8` for free via the bridge.
* `MP_12_P_64` is the noncommutative Hilbert basis theorem, `isNoetherianRing_polynomial` (new, in
  `DartLean/Slop/Polynomial/NoetherianPolynomial.lean`) — mathlib's own `Polynomial.isNoetherianRing` is
  `CommRing`-only (see that file's docstring for exactly where the commutative-only proof breaks
  for a general noncommutative ring, and how the general case is recovered).
* `MP_14_P_64` is its power series analogue, `isNoetherianRing_powerSeries` (new, in
  `DartLean/Slop/PowerSeries/NoetherianPowerSeries.lean`). Mathlib's own `IsNoetherianRing R⟦X⟧` instance is
  likewise `CommRing`-only, but here the commutativity is not cosmetic: that proof runs through
  Cohen's theorem (`IsNoetherianRing.of_prime`), which has no noncommutative analogue. The new
  file instead follows McConnell–Robson (Theorem 1.4.5 reducing to 1.2.9(iv)), replacing
  polynomial *degree* and `Ideal.leadingCoeffNth` by power series *order* and a new
  `orderCoeffIdeal`, and summing the resulting infinite approximation process into honest
  `PowerSeries.mk` coefficients.
-/

/-- **Matrix rings over a Noetherian ring are Noetherian.** Direct, with no Morita theory: `Mₙ(R)`
is a finitely generated `R`-module (`Module.Finite R (Matrix n n R)`, it is free of rank `n²`) and
`R` acts on it entrywise, which is *left multiplication by the scalar matrix*, so
`IsScalarTower R Mₙ(R) Mₙ(R)` holds and `IsNoetherianRing.of_finite` applies — i.e. every left
ideal of `Mₙ(R)` is in particular an `R`-submodule of the Noetherian `R`-module `Mₙ(R)`, so ACC on
`R`-submodules restricts to ACC on left ideals. This is exactly mathlib's
`instIsNoetherianRingMatrix` (`Mathlib/RingTheory/Artinian/Module.lean`), found by `infer_instance`.

`MP_2`'s hypothesis `0 < n` is not needed: `M₀(R)` is the zero ring, which is Noetherian. -/
@[dart_metaproperty]
theorem MP_2_P_64 : MP_2 P_64 := by
  dsimp [MP_2, P_64]
  intro R _ n _ hR
  have : IsNoetherianRing R := hR
  infer_instance

/-- **Quotients of Noetherian rings are Noetherian.** `isNoetherianRing_of_surjective` applies to
*any* surjective ring hom, so `MP_4`'s hypothesis `I ≠ ⊤` is never used — the zero ring (`I = ⊤`)
is itself trivially Noetherian. -/
@[dart_metaproperty]
theorem MP_4_P_64 : MP_4 P_64 := by
  dsimp [MP_4, P_64]
  intro R _ I _ hR
  have : IsNoetherianRing R := hR
  exact isNoetherianRing_of_surjective R I.ringCon.Quotient I.ringCon.mk' I.ringCon.mk'_surjective

/-- **Finite products of Noetherian rings are Noetherian**, directly from mathlib's `Pi` instance
(`IsNoetherianRing (Π i, R i)` for `[Finite ι]` and each factor Noetherian). -/
@[dart_metaproperty]
theorem MP_5_P_64 : MP_5 P_64 := by
  dsimp [MP_5, P_64]
  intro ι _ _ R _ hR
  have : ∀ i, IsNoetherianRing (R i) := hR
  infer_instance

/-- **The corner `eRe` for an *arbitrary* idempotent `e`** — `Corner.isNoetherianRing`
(`DartLean/Slop/Matrix/Corner.lean`) needs no fullness hypothesis at all. -/
@[dart_metaproperty]
theorem MP_7_P_64 : MP_7 P_64 := by
  dsimp [MP_7, P_64]
  intro R _ e idem hR
  have : IsNoetherianRing R := hR
  exact Corner.isNoetherianRing idem

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_64` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is not needed. -/
@[dart_metaproperty]
theorem MP_8_P_64 : MP_8 P_64 := MP_8_of_MP_7 MP_7_P_64

/-- **Morita invariance of Noetherian-ness.** Free from `MP_2_P_64`/`MP_8_P_64` via `DartLean.Morita`'s
generic `MP_1_of_MP_2_and_MP_8` bridge (Lam, *A First Course in Noncommutative Rings*, Theorem
18.33 / *Lectures on Modules and Rings*, Corollary (18.35): every ring Morita equivalent to `R` is
a full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_64 : MP_1 P_64 := MP_1_of_MP_2_and_MP_8 MP_2_P_64 MP_8_P_64

/-- **Localizations of a Noetherian commutative ring are Noetherian**, directly from mathlib's
`IsLocalization.isNoetherianRing` instance for `Localization S`. The `Nontrivial (Localization S)`
hypothesis carried by `MP_9`'s definition is never used — the instance holds unconditionally
(the zero ring is itself trivially Noetherian), but `MP_9` is a generic framework definition
shared by every property, so there is no property-specific stronger statement to derive here. -/
@[dart_metaproperty]
theorem MP_9_P_64 : MP_9 P_64 := by
  dsimp [MP_9, P_64]
  intro R _ S _ hR
  have : IsNoetherianRing R := hR
  infer_instance

/-- **Polynomial rings over a Noetherian ring are Noetherian** (Hilbert basis theorem, general
noncommutative case): `isNoetherianRing_polynomial`, `DartLean/Slop/Polynomial/NoetherianPolynomial.lean`. -/
@[dart_metaproperty]
theorem MP_12_P_64 : MP_12 P_64 := by
  dsimp [MP_12, P_64]
  intro R _ hR
  have : IsNoetherianRing R := hR
  exact isNoetherianRing_polynomial

/-- **Power series rings over a Noetherian ring are Noetherian** (the power series analogue of the
Hilbert basis theorem, general noncommutative case): `isNoetherianRing_powerSeries`,
`DartLean/Slop/PowerSeries/NoetherianPowerSeries.lean`. Mathlib's own `IsNoetherianRing R⟦X⟧` instance is
`CommRing`-only and proved via Cohen's theorem (a commutative ring is Noetherian as soon as every
prime ideal is finitely generated), a genuinely commutative-algebra argument with no
noncommutative analogue — so unlike `MP_12_P_64` this one is not recovered by a centrality
substitution but by an order-filtration argument. -/
@[dart_metaproperty]
theorem MP_14_P_64 : MP_14 P_64 := by
  dsimp [MP_14, P_64]
  intro R _ hR
  have : IsNoetherianRing R := hR
  exact isNoetherianRing_powerSeries

/-- **Finitely generated algebras over a Noetherian commutative ring are Noetherian.**
DART-unrecorded (`METAPROP_000015` has no record for `PROP_000064`).

This is the Hilbert basis theorem in its usual corollary form: a finite-type `R`-algebra is a
quotient of `MvPolynomial (Fin n) R`, which is Noetherian by `MP_12_P_64` iterated, and quotients
of Noetherian rings are Noetherian (`MP_4_P_64`).  Mathlib packages the whole implication as
`Algebra.FiniteType.isNoetherianRing`.  Atiyah–Macdonald, Corollary 7.7. -/
@[dart_metaproperty]
theorem MP_15_P_64 : MP_15 P_64 := by
  dsimp [MP_15, P_64]
  intro R _ A _ _ _ _ hR
  have : IsNoetherianRing R := hR
  exact Algebra.FiniteType.isNoetherianRing R A

end DartLean
