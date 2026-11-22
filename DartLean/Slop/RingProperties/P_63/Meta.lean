module

public import DartLean.Slop.Completion.AdicCompletionEngines
public import DartLean.Slop.NCAdicCompletion.Engines
public import DartLean.RingMetaProperty
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Matrix.Morita
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_63` (Artinian rings)

DART records `MP_1` (Morita invariance, via the generic `MP_1_of_MP_2_and_MP_8` bridge in
`DartLean/Slop/Matrix/Morita.lean`), `MP_2` (matrix rings, proved *directly* — see below), `MP_4`
(quotients), `MP_5` (finite products), and `MP_8` (full-idempotent corner, via the generic
`MP_8_of_MP_7` bridge from the stronger unconditional `MP_7`, `Corner.isArtinianRing` in
`DartLean/Slop/Matrix/Corner.lean`) — the exact dual list of
`P_64`'s (Noetherian), with the same free upgrades:

* `MP_2_P_63` is independent of `MP_1_P_63` (not `MP_2_of_MP_1 MP_1_P_63`): mathlib's `IsArtinianRing (Matrix n n R)` instance settles it
  outright, and `MP_1_P_63` is then derived *from* it together with `MP_8_P_63`.
* `MP_4_P_63` needs no properness of the ideal at all, matching `MP_4`'s hypothesis (`I ≠ ⊤`)
  already allowing it — `Function.Surjective.isArtinianRing` applies to any surjective ring hom.
* `MP_5_P_63` is Mathlib's own `IsArtinianRing (Π i, R i)` instance for `Finite ι`.
* `MP_7_P_63`/`MP_8_P_63`: `Corner.isArtinianRing` (new, in `DartLean/Slop/Matrix/Corner.lean`) is the
  Artinian dual of `Corner.isNoetherianRing`, pulling back well-foundedness of `<` on `Ideal R`
  (rather than `>`) along the *same* order embedding `Corner.toIdealOrderEmbedding` used there — no
  fullness needed, so this file proves the strictly stronger unconditional `MP_7`, and DART's
  `MP_8` (full-idempotent case) is a free specialization.

DART records `MP_3`/`MP_6`/`MP_12` as **false** for `PROP_000063` (subrings, arbitrary products,
polynomial rings), consistent with `MP_5_P_64`/`MP_6_P_64` and `MP_12_P_64` not existing for
Artinian-ness either — e.g. `ℤ` is a subring of `ℚ` (Artinian) but is not itself Artinian, and
`k[x]` is a polynomial ring over the Artinian (indeed a field) `k` but is not Artinian. -/

/-- **Matrix rings over an Artinian ring are Artinian.** Direct, with no Morita theory: `Mₙ(R)` is
a finitely generated `R`-module (`Module.Finite R (Matrix n n R)`, it is free of rank `n²`) and `R`
acts on it entrywise, which is *left multiplication by the scalar matrix*, so
`IsScalarTower R Mₙ(R) Mₙ(R)` holds and `IsArtinianRing.of_finite` applies — i.e. every left ideal
of `Mₙ(R)` is in particular an `R`-submodule of the Artinian `R`-module `Mₙ(R)`, so DCC on
`R`-submodules restricts to DCC on left ideals. This is exactly mathlib's `instIsArtinianRingMatrix`
(`Mathlib/RingTheory/Artinian/Module.lean`), found by `infer_instance`.

`MP_2`'s hypothesis `0 < n` is not needed: `M₀(R)` is the zero ring, which is Artinian. -/
@[dart_metaproperty]
theorem MP_2_P_63 : MP_2 P_63 := by
  dsimp [MP_2, P_63]
  intro R _ n _ hR
  have : IsArtinianRing R := hR
  infer_instance

/-- **Quotients of Artinian rings are Artinian.** `Function.Surjective.isArtinianRing` applies to
*any* surjective ring hom, so `MP_4`'s hypothesis `I ≠ ⊤` is never used — the zero ring (`I = ⊤`)
is itself trivially Artinian. -/
@[dart_metaproperty]
theorem MP_4_P_63 : MP_4 P_63 := by
  dsimp [MP_4, P_63]
  intro R _ I _ hR
  have : IsArtinianRing R := hR
  exact I.ringCon.mk'_surjective.isArtinianRing

/-- **Finite products of Artinian rings are Artinian**, directly from Mathlib's `Pi` instance
(`IsArtinianRing (Π i, R i)` for `[Finite ι]` and each factor Artinian). -/
@[dart_metaproperty]
theorem MP_5_P_63 : MP_5 P_63 := by
  dsimp [MP_5, P_63]
  intro ι _ _ R _ hR
  have : ∀ i, IsArtinianRing (R i) := hR
  infer_instance

/-- **The corner `eRe` for an *arbitrary* idempotent `e`** — `Corner.isArtinianRing`
(`DartLean/Slop/Matrix/Corner.lean`) needs no fullness hypothesis at all. -/
@[dart_metaproperty]
theorem MP_7_P_63 : MP_7 P_63 := by
  dsimp [MP_7, P_63]
  intro R _ e idem hR
  have : IsArtinianRing R := hR
  exact Corner.isArtinianRing idem

/-- **The full-idempotent corner.** A free specialization of `MP_7_P_63` via the generic
`MP_8_of_MP_7` bridge: fullness of `e` is not needed. -/
@[dart_metaproperty]
theorem MP_8_P_63 : MP_8 P_63 := MP_8_of_MP_7 MP_7_P_63

/-- **Morita invariance.** Free from `MP_2_P_63`/`MP_8_P_63` via `DartLean.Morita`'s generic
`MP_1_of_MP_2_and_MP_8` bridge (Lam, *A First Course in Noncommutative Rings*, Theorem 18.33 /
*Lectures on Modules and Rings*, Corollary (18.35): every ring Morita equivalent to `R` is a
full-idempotent corner of a matrix ring over `R`). -/
@[dart_metaproperty]
theorem MP_1_P_63 : MP_1 P_63 := MP_1_of_MP_2_and_MP_8 MP_2_P_63 MP_8_P_63

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000063`).

A localization of a commutative Artinian ring is Artinian.  Classical (Atiyah–Macdonald, Ch. 8:
an Artinian ring is a finite product of Artinian local rings, and inverting a multiplicative set
just deletes the factors it meets), but Mathlib proves it in a sharper, more elementary form:
`IsArtinianRing.localization_surjective` shows `algebraMap R (Localization S)` is *surjective* for
`R` Artinian — localizing an Artinian ring can only lose elements — whence
`IsArtinianRing (Localization S)` by `Function.Surjective.isArtinianRing`.  Mathlib packages that
as an instance (`Mathlib/RingTheory/Artinian/Ring.lean`), so the proof is instance search.

`MP_9`'s `Nontrivial (Localization S)` side condition is not used: the zero ring is Artinian.

Contrast `MP_9_P_64` (Noetherian), which needs the genuine order-embedding argument
(`IsLocalization.isNoetherianRing`); here the map is outright surjective, which is strictly
stronger and specific to the Artinian side.  Note the surjectivity also re-proves `MP_4_P_63`'s
route, i.e. for Artinian rings `MP_9` factors through `MP_4`. -/
@[dart_metaproperty]
theorem MP_9_P_63 : MP_9 P_63 := by
  dsimp [MP_9, P_63, RingProperty.left]
  intro R _ S _ h
  have : IsArtinianRing R := h
  infer_instance

/-! ### `MP_13` (adic completion) is **TRUE** for `P_63` -/

/-- **The `I`-adic completion of a (left) Artinian ring is Artinian**, for every proper two-sided
ideal `I`.  DART-unrecorded (`METAPROP_000013` has a record only for `PROP_000114`).

The chain `I ⊇ I² ⊇ I³ ⊇ ⋯` is **descending**, so it is precisely the *Artinian* hypothesis that
makes it stabilize (`exists_pow_stable_of_isArtinianRing`).  Once it has stabilized the inverse
limit collapses onto one stage (`NCAdicCompletion.equivQuotientOfPowStable`), a quotient of an
Artinian ring (`MP_13_of_MP_4_of_stable`, with `MP_4_P_63`). -/
@[dart_metaproperty]
theorem MP_13_P_63 : MP_13 P_63 :=
  DartLean.MP_13_of_MP_4_of_stable MP_4_P_63 fun {A} _ hA I _ _ => by
    have : IsArtinianRing A := hA
    obtain ⟨N, -, hN⟩ := DartLean.exists_pow_stable_of_isArtinianRing I
    exact ⟨N, hN⟩

end DartLean
