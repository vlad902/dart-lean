module

public import DartLean.Slop.RingProperties.P_99.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiSocle
public import DartLean.Slop.Socle.MatrixSocle
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesSocle
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_99` (finitely generated socle)

DART records **nothing at all** for `PROP_000099`.  This file supplies the full-corner
metaproperty `MP_8`, together with the shared socle/corner infrastructure that
`DartLean/Slop/RingProperties/P_101/Meta.lean` (essential socle) also uses.

## The socle of a full corner

The single fact both properties need is

```
Corner.spanIdeal he (socle eRe) = socle R ⊓ Re            (`Corner.spanIdeal_socle`)
```

for a **full** idempotent `e` — i.e. under the left-ideal lattice isomorphism
`Ideal (eRe) ≃ [⊥, Re]` (engine (2): `Corner.spanIdeal`/`Corner.cornerIdeal`) the socle of the
corner corresponds to the part of the socle of `R` that lies inside `Re`.  Classically this is
`Soc(eRe) = e·Soc(R)` (Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §§9, 21),
i.e. the statement that a Morita equivalence carries socles to socles.

Both inclusions are elementary:

* `⊆` is `Corner.isAtom_spanIdeal`: the lattice iso sends atoms to atoms, so a simple left ideal
  of `eRe` spans a simple left ideal of `R`, which lies under `Soc R`.
* `⊇` is where fullness enters, through `Corner.isAtom_cornerIdeal`.  Right multiplication by `e`
  is `R`-linear and fixes `Soc R ⊓ Re` pointwise, so it is enough to see that
  `Soc R · e ≤ R·Soc(eRe)`; and the image of an atom under an `R`-linear map is `⊥` or again an
  atom (`isAtom_map_of_isAtom`), this time one lying inside `Re`, whose trace on `eRe` is an atom
  of `eRe` and hence sits under `Soc(eRe)`.

A by-product recorded here for reuse: **the socle is stable under right multiplication**
(`Corner.socle_map_rmulEnd`), i.e. the left socle is a two-sided ideal — proved lattice-wise from
`isAtom_map_of_isAtom` rather than elementwise. -/

namespace Corner

variable {R : Type u} [Ring R] {e : R} (he : IsIdempotentElem e)

/-- **The left socle is a right ideal**: right multiplication by any `c : R` maps `Soc R` into
itself, because an `R`-linear image of an atom is `⊥` or an atom. -/
theorem socle_map_rmulEnd (c : R) : Submodule.map (rmulEnd c) (Ring.socle R) ≤ Ring.socle R := by
  classical
  rw [Submodule.map_le_iff_le_comap, Ring.socle_def]
  refine sSup_le fun S hS => fun x hx => ?_
  rw [Submodule.mem_comap]
  by_cases h0 : Submodule.map (rmulEnd c) S = ⊥
  · have hx0 : rmulEnd c x ∈ (⊥ : Ideal R) := h0 ▸ Submodule.mem_map_of_mem hx
    rw [Submodule.mem_bot] at hx0
    rw [hx0]
    exact Submodule.zero_mem _
  · have hatom : IsAtom (Submodule.map (rmulEnd c) S) :=
      isAtom_map_of_isAtom _ (isSimpleModule_iff_isAtom.mp hS) h0
    have hle : Submodule.map (rmulEnd c) S ≤ Ring.socle R :=
      TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hatom)
    simpa only [Ring.socle_def] using hle (Submodule.mem_map_of_mem hx)

include he in
/-- Right multiplication by `e` cuts `Soc R` down to `Soc R ⊓ Re`. -/
theorem map_rmulEnd_socle_eq :
    Submodule.map (rmulEnd e) (Ring.socle R) = Ring.socle R ⊓ Ideal.span ({e} : Set R) := by
  refine le_antisymm (le_inf (socle_map_rmulEnd e) ?_) fun x hx => ?_
  · rintro _ ⟨x, -, rfl⟩
    exact Ideal.mem_span_singleton'.2 ⟨x, rfl⟩
  · exact ⟨x, hx.1, (TauCeti.mem_span_singleton_iff_mul_eq_self he).mp hx.2⟩

/-- The socle of the corner is contained in `Soc R ∩ eRe`: an atom of `eRe` spans an atom of
`R`. -/
theorem socle_corner_le_cornerIdeal (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    Ring.socle he.Corner ≤ cornerIdeal he (Ring.socle R) := by
  rw [Ring.socle_def]
  refine sSup_le fun K hK => fun p hp => ?_
  have h1 : IsAtom (spanIdeal he K) :=
    isAtom_spanIdeal he hfull (isSimpleModule_iff_isAtom.mp hK)
  have h2 : spanIdeal he K ≤ Ring.socle R := TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr h1)
  exact h2 (val_mem_spanIdeal he K hp)

/-- **The socle of the corner spans the part of the socle of `R` inside `Re`.**  This is the
elementary form of `Soc(eRe) = e·Soc(R)`. -/
theorem spanIdeal_socle (hfull : TwoSidedIdeal.span ({e} : Set R) = ⊤) :
    spanIdeal he (Ring.socle he.Corner) = Ring.socle R ⊓ Ideal.span ({e} : Set R) := by
  classical
  refine le_antisymm (le_inf ?_ (spanIdeal_le_span_self he _)) ?_
  · refine Ideal.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    exact socle_corner_le_cornerIdeal he hfull hq
  · -- fullness puts atoms of `R` inside `Re`, where they are visible in `eRe`
    rw [← map_rmulEnd_socle_eq he, Submodule.map_le_iff_le_comap, Ring.socle_def]
    refine sSup_le fun S hS => fun x hx => ?_
    rw [Submodule.mem_comap]
    by_cases h0 : Submodule.map (rmulEnd e) S = ⊥
    · have hx0 : rmulEnd e x ∈ (⊥ : Ideal R) := h0 ▸ Submodule.mem_map_of_mem hx
      rw [Submodule.mem_bot] at hx0
      rw [hx0]
      exact Submodule.zero_mem _
    · have hatom : IsAtom (Submodule.map (rmulEnd e) S) :=
        isAtom_map_of_isAtom _ (isSimpleModule_iff_isAtom.mp hS) h0
      have hsub : Submodule.map (rmulEnd e) S ≤ Ideal.span ({e} : Set R) := by
        rintro _ ⟨y, -, rfl⟩
        exact Ideal.mem_span_singleton'.2 ⟨y, rfl⟩
      have hcatom : IsAtom (cornerIdeal he (Submodule.map (rmulEnd e) S)) :=
        isAtom_cornerIdeal he hfull hsub hatom
      have hcle : cornerIdeal he (Submodule.map (rmulEnd e) S) ≤ Ring.socle he.Corner :=
        TauCeti.le_socle (isSimpleModule_iff_isAtom.mpr hcatom)
      have hback : Submodule.map (rmulEnd e) S ≤ spanIdeal he (Ring.socle he.Corner) := by
        conv_lhs => rw [← spanIdeal_cornerIdeal he hfull hsub]
        exact spanIdeal_mono he hcle
      exact hback (Submodule.mem_map_of_mem hx)

end Corner

/-! ## Full corners (`MP_8`)

**DART-unrecorded (`METAPROP_000008` has no record for `PROP_000099`; in fact DART records no
metaproperty whatsoever for it).**

With `Corner.spanIdeal_socle` in hand the proof is three moves: `Soc R ⊓ Re` is the image of the
finitely generated `Soc R` under the `R`-linear map `x ↦ xe`, hence finitely generated; it *is*
`R·Soc(eRe)` by the lemma; and `Corner.sub_finite_of_finite` (the corner functor preserves finite
generation, for a full idempotent) together with `Corner.spanIdealEquiv : e•(R·K) ≃ₗ[eRe] K`
transports that back down to `Soc(eRe)`.

Note the contrast with `P_100` (nonzero socle), whose `MP_8` needs only the existence half of the
same atom machinery: here the *whole* socle has to be identified, and in particular the
fullness-free inclusion `R·Soc(eRe) ≤ Soc R` is what keeps the finitely generated bound honest. -/

/-- **`MP_8` for `PROP_000099` (finitely generated socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_8_P_99 : MP_8 P_99 := by
  dsimp [MP_8, P_99, RingProperty.left]
  intro R _ e he hfull h
  have hfg : (Corner.spanIdeal he (Ring.socle he.Corner)).FG := by
    rw [Corner.spanIdeal_socle he hfull, ← Corner.map_rmulEnd_socle_eq he]
    exact Submodule.FG.map (f := Corner.rmulEnd e) h
  have : Module.Finite R ↥(Corner.spanIdeal he (Ring.socle he.Corner)) := Module.Finite.iff_fg.2 hfg
  have : Module.Finite he.Corner ↥(Corner.sub he ↥(Corner.spanIdeal he (Ring.socle he.Corner))) :=
    Corner.sub_finite_of_finite he hfull
  have : Module.Finite he.Corner ↥(Ring.socle he.Corner) :=
    Module.Finite.equiv (Corner.spanIdealEquiv he (Ring.socle he.Corner))
  exact Module.Finite.iff_fg.1 this

/-! ## Matrix rings (`MP_2`) and Morita invariance (`MP_1`)

**DART-unrecorded (`METAPROP_000001`/`METAPROP_000002` have no record for `PROP_000099`).**  Both are **TRUE**.

Classically `Soc(Mₙ(R)) = Mₙ(Soc R)` (Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
GTM **131**, §11; Anderson–Fuller, *Rings and Categories of Modules*, GTM **13**, §9), and
`Mₙ(Soc R)` is generated by the `n·g` elements `x_g E_{1j}` when `Soc R = ∑_g R x_g`.

The Lean proof is the corner engine run **backwards** (the shape of
`Corner.injective_matrix_of_index`) plus one matrix-specific step.  With `A := Mₙ(R)` and
`E := E_{i₀i₀}`, a *full* idempotent with `EAE ≅ R`:

1. `Soc(EAE)` is finitely generated (transport along `Corner.matrixCornerEquiv`);
2. `Corner.spanIdeal_fg` makes `A·Soc(EAE)` finitely generated, and `Corner.spanIdeal_socle`
   identifies it with the column part `Soc A ⊓ A·E`;
3. `MatrixSocle.fg_socle_of_fg_inf` recovers all of `Soc A` from that column part as the finite
   sum `Soc A = ⨆ⱼ (Soc A ⊓ A·E)·E_{i₀ j}` — the column decomposition
   `x = ∑ⱼ (x E_{j i₀}) E_{i₀ j}` together with two-sidedness of the left socle.

Contrast `MP_6` below, which is *false*: an infinite product breaks the finiteness that the
`n`-fold column sum supplies here.

`MP_1` is then free from `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) together with
`MP_8_P_99` above. -/

/-- **`MP_2` for `PROP_000099` (finitely generated socle)** — DART-unrecorded. -/
@[dart_metaproperty]
theorem MP_2_P_99 : MP_2.{u} P_99 := by
  dsimp [MP_2, P_99, RingProperty.left]
  intro R _ n hn h
  have he := Corner.matrixUnit_idem (R := R) (⟨0, hn⟩ : Fin n)
  have hfull := Corner.matrixUnit_full (R := R) (⟨0, hn⟩ : Fin n)
  have hcorner : (Ring.socle he.Corner).FG :=
    P_99.well_defined (Corner.matrixCornerEquiv (⟨0, hn⟩ : Fin n)).symm h
  have h1 : (Corner.spanIdeal he (Ring.socle he.Corner)).FG :=
    Corner.spanIdeal_fg he (Ring.socle he.Corner) hcorner
  rw [Corner.spanIdeal_socle he hfull] at h1
  exact MatrixSocle.fg_socle_of_fg_inf (⟨0, hn⟩ : Fin n) h1

/-- **`MP_1` for `PROP_000099` (finitely generated socle)** — DART-unrecorded.
Free from `MP_2_P_99` and `MP_8_P_99`. -/
@[dart_metaproperty]
theorem MP_1_P_99 : MP_1.{u} P_99 := MP_1_of_MP_2_and_MP_8 MP_2_P_99 MP_8_P_99

/-! ## Products (`MP_5` / `MP_6`): the classic finite/infinite split

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000099`).

Both halves come straight from `DartLean/Slop/Products/PiSocle.lean`:

* **`MP_5` is TRUE.**  `soc(∏ᵢ Rᵢ) = ∏ᵢ soc(Rᵢ)` for a finite index type (`PiSocle.socle_pi`),
  and a finite product of f.g. modules is f.g. — concretely `soc(∏ᵢ Rᵢ) = ⨆ᵢ singleI i (soc Rᵢ)`
  with each summand generated by the images of a generating set of `soc(Rᵢ)` under `Pi.single i`
  (`PiSocle.fg_socle_pi`).
* **`MP_6` is FALSE.**  Every minimal left ideal of a product lives in a single coordinate, so
  `soc(∏ᵢ Rᵢ)` consists of *finitely supported* tuples (`PiSocle.socle_le_finsupp`), whereas a
  finite generating set has finite total support.  Hence at most finitely many factors may have a
  nonzero socle (`PiSocle.finite_support_of_fg_socle`).  The standing witness `∏_ℕ 𝔽₂` has all
  countably many socles equal to `⊤`, so its socle `⊕_ℕ 𝔽₂` is not finitely generated. -/

/-- **Finite products preserve a finitely generated socle.** -/
@[dart_metaproperty]
theorem MP_5_P_99 : MP_5.{u} P_99 := by
  dsimp [MP_5, P_99, RingProperty.left]
  intro ι _ _ R _ hR
  exact PiSocle.fg_socle_pi hR

/-! ## Polynomial and power series rings

**DART-unrecorded (`METAPROP_000012`/`METAPROP_000014` has no record for `PROP_000099`).**

Both are true for a degenerate but decisive reason: `R[X]` and `R⟦X⟧` have **no minimal left
ideal at all** (`DartLean/Slop/Polynomial/PolynomialPowerSeriesSocle.lean`), whatever `R` is, so their socle
is `⊥`, which is finitely generated.  No hypothesis on `R` is used.  Classically this is the
statement `Soc(R[X]) = Soc(R⟦X⟧) = 0` (Lam, *A First Course in Noncommutative Rings*, 2nd ed.,
§11); the proof here is the order argument: a minimal left ideal `I` would satisfy
`I = R[X](Xf)` for `0 ≠ f ∈ I`, forcing `f = g·X·f` and hence `ord f ≥ ord f + 1`. -/

/-- **Polynomial rings.**  DART-unrecorded.
`socle R[X] = ⊥` for every ring `R`, and `⊥` is finitely generated. -/
@[dart_metaproperty]
theorem MP_12_P_99 : MP_12 P_99 := by
  dsimp [MP_12, P_99, RingProperty.left]
  intro R _ _
  rw [socle_polynomial_eq_bot]
  exact Submodule.fg_bot

/-- **Power series rings.**  DART-unrecorded.
`socle R⟦X⟧ = ⊥` for every ring `R`, and `⊥` is finitely generated. -/
@[dart_metaproperty]
theorem MP_14_P_99 : MP_14 P_99 := by
  dsimp [MP_14, P_99, RingProperty.left]
  intro R _ _
  rw [socle_powerSeries_eq_bot]
  exact Submodule.fg_bot

end DartLean
