module

public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.Framework.LocalMetaProperty
public import DartLean.Slop.Products.PiChainConditions
public import DartLean.Slop.ChainConditions.PolynomialUniform
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

namespace DartLean

universe u

/-! # Metaproperties of `P_85` (finite uniform/Goldie dimension)

DART records exactly three positive metaproperties for `PROP_000085`: Morita invariance (`MP_1`),
matrix-stability (`MP_2`), and the full-idempotent corner (`MP_8`).
`METAPROP_000006` (arbitrary products, `MP_6`) is recorded `false` (witnessed by `RING_000057` in
DART's own data), and `METAPROP_000016` (`MP_16`) is recorded `false`, which follows from it
(`¬ MP_16 P_85`).
`METAPROP_000003` (subrings, `MP_3`) is DART-unrecorded and false; the closure derives it from
`not_MP_10_P_85` via `MP_10_of_MP_3`.

All three are true, standard consequences of "finite uniform dimension is Morita invariant"
(T. Y. Lam, *Lectures on Modules and Rings*, GTM 189, Exercise 18.6), and **all three are proved
here**: `MP_8_P_85` via `Corner.disjoint_spanIdeal_of_disjoint`, `MP_2_P_85` by
running the same corner equivalence backwards at the full idempotent `E_{i₀i₀}` of `Mₙ(R)`, and
`MP_1_P_85` from the two of them through `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) —
Lam's Corollary (18.35) route.

**`MP_7 P_85` (arbitrary, non-full idempotent corner) is REFUTED.** Finite
uniform dimension does not pass to `eRe` for a general idempotent: `R = [[E, E],[0, k⟨x,y⟩]]`
(triangular, `E` a division ring containing the free algebra `k⟨x,y⟩`) has `u.dim(_R R) = 2` but
`e₂₂ R e₂₂ ≅ k⟨x,y⟩` has infinite uniform dimension (independent ideals `B·(xyⁱx)`). General
recipe: for any `A` with `u.dim(_A A) < ∞` and any subring `B ⊆ A`, `[[A, A],[0, B]]` has
`u.dim = 2·u.dim(_A A)` while `e₂₂Re₂₂ ≅ B` is unconstrained — so every `MP_3` counterexample here
is automatically an `MP_7` one too. This does not
affect `MP_8_P_85` below, which assumes `e` full. -/

open Matrix in
/-- **Matrix rings.**  `Mₙ(R)` has finite uniform dimension whenever `R` does (`u.dim ₐMₙ(R) =
n · u.dim _R R`; Lam, *Lectures on Modules and Rings*, (6.62)).

The proof runs the corner equivalence of `DartLean/Slop/Matrix/CornerMorita.lean` **backwards**, exactly
as `Corner.injective_matrix` does for self-injectivity.  Write `A = Mₙ(R)` and `e = E_{i₀i₀}`, a
full idempotent of `A` with `eAe ≅ R` (`Corner.matrixCornerEquiv`).  Then:

* `u.dim` of the corner ring `S = eAe` over itself is finite, by transport along that ring
  isomorphism;
* `Corner.spanIdealEquiv` at `K = ⊤` identifies `e • (A·e)` with `S` itself, so the column module
  `Ae = A·E_{i₀i₀}` has finite uniform dimension *as an `A`-module*: an infinite independent family
  of `A`-submodules of `Ae` would push forward, through `Corner.subSubmodule` (nonzero-reflecting
  by `Corner.subSubmodule_ne_bot` because `e` is full, independence-preserving by
  `Corner.subSubmodule_iSupIndep`), to one of `S`-submodules of `e • (A·e) ≅ S`;
* `A ≅ (Ae)ⁿ` (`Corner.matrixColEquiv` — a matrix is the list of its columns), and finite uniform
  dimension is preserved by finite direct sums (`hasFiniteUniformDimension_pi_fin`,
  `DartLean/Slop/ChainConditions/GoldieDimension.lean`). -/
@[dart_metaproperty]
theorem MP_2_P_85 : MP_2 P_85 := by
  dsimp [MP_2, P_85, RingProperty.left]
  intro R _ n hn hR
  set i₀ : Fin n := ⟨0, hn⟩ with hi₀
  set idem := Corner.matrixUnit_idem (R := R) i₀ with hidem
  have hfull := Corner.matrixUnit_full (R := R) i₀
  -- the corner ring `S = eAe ≅ R` has finite uniform dimension over itself
  have hS : HasFiniteUniformDimension idem.Corner idem.Corner :=
    P_85.well_defined (Corner.matrixCornerEquiv i₀).symm hR
  have hTop : HasFiniteUniformDimension idem.Corner ↥(⊤ : Ideal idem.Corner) :=
    hasFiniteUniformDimension_congr Submodule.topEquiv.symm hS
  have hsub : HasFiniteUniformDimension idem.Corner
      ↥(Corner.sub idem ↥(Corner.spanIdeal idem (⊤ : Ideal idem.Corner))) :=
    hasFiniteUniformDimension_congr (Corner.spanIdealEquiv idem ⊤).symm hTop
  -- reflect back: the column module `Ae` has finite uniform dimension over `A`
  have hcol : HasFiniteUniformDimension (Matrix (Fin n) (Fin n) R)
      ↥(Corner.spanIdeal idem (⊤ : Ideal idem.Corner)) := by
    rintro ⟨f, hne, hind⟩
    exact hsub ⟨fun k => Corner.subSubmodule idem (f k),
      fun k => Corner.subSubmodule_ne_bot idem hfull (hne k),
      Corner.subSubmodule_iSupIndep idem f hind⟩
  rw [Corner.spanIdeal_top idem] at hcol
  -- `A ≅ (Ae)ⁿ`
  exact hasFiniteUniformDimension_congr (Corner.matrixColEquiv i₀).symm
    (hasFiniteUniformDimension_pi_fin hcol n)

/-- **The full-idempotent corner.**  Given an independent family `f` of nonzero ideals of `eRe`,
`n ↦ spanIdeal idem (f n)` is an independent family of nonzero ideals of `R`, contradicting `hR`:

* Nonzero: a nonzero `q ∈ f n` gives `q.1 ≠ 0` in `spanIdeal idem (f n)` (`val_mem_spanIdeal`).
* Independent: `Corner.disjoint_spanIdeal_of_disjoint` turns `Disjoint (f n) (⨆_{j≠n} f j)`
  (from `iSupIndep f`) into `Disjoint (spanIdeal idem (f n)) (spanIdeal idem (⨆_{j≠n} f j))`;
  since `spanIdeal` is monotone, `⨆_{j≠n} spanIdeal idem (f j) ≤ spanIdeal idem (⨆_{j≠n} f j)`,
  so `Disjoint.mono_right` gives `Disjoint (spanIdeal idem (f n)) (⨆_{j≠n} spanIdeal idem (f j))`. -/
@[dart_metaproperty]
theorem MP_8_P_85 : MP_8 P_85 := by
  dsimp [MP_8, P_85, RingProperty.left]
  intro R _ e idem hfull hR
  rintro ⟨f, hfne, hfind⟩
  refine hR ⟨fun n => Corner.spanIdeal idem (f n), fun n => ?_, ?_⟩
  · obtain ⟨q, hq, hq0⟩ := (Submodule.ne_bot_iff _).mp (hfne n)
    refine (Submodule.ne_bot_iff _).mpr ⟨q.val, Corner.val_mem_spanIdeal idem (f n) hq, ?_⟩
    intro h
    exact hq0 (Subtype.ext (by rw [h]; rfl))
  · rw [iSupIndep_def]
    intro n
    have hd := iSupIndep_def.mp hfind n
    have hd2 := Corner.disjoint_spanIdeal_of_disjoint idem hfull (f n)
      (⨆ j, ⨆ (_ : j ≠ n), f j) hd
    refine hd2.mono_right (iSup_le fun j => iSup_le fun hj => ?_)
    exact Corner.spanIdeal_mono idem (le_iSup₂ (f := fun j (_ : j ≠ n) => f j) j hj)

/-- **Morita invariance.** Lam, *Lectures on Modules and Rings*, §18 Exercise 6 (numbered 18.6):
*"Show that `u.dim R_R < ∞` is a Morita invariant property."* (DART's own citation for
`METAPROP_000001`/`PROP_000085`, `CITE_000586`, points to the worked solution in Lam's companion
*Exercises in Modules and Rings*, Exercise 18.6, p. 360.)

`MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) reduces this to `MP_2_P_85` (matrix rings)
plus `MP_8_P_85` (full-idempotent corners) — Lam's Corollary (18.35) route. -/
@[dart_metaproperty]
theorem MP_1_P_85 : MP_1 P_85 := MP_1_of_MP_2_and_MP_8 MP_2_P_85 MP_8_P_85

/-! ### Products (`MP_5` true, `MP_6` false)

DART-unrecorded (neither `METAPROP_000005` nor `METAPROP_000006` has a record for `PROP_000085`).

This is the classical additivity `u.dim (R × S) = u.dim R + u.dim S` in its contrapositive,
chain-condition form, and the proof is a pigeonhole rather than a dimension count:

* **Projections preserve independence** (`PiIdeal.iSupIndep_proj`, no finiteness).  If
  `y ∈ proj A i ⊓ proj B i` with `A ⊓ B = ⊥`, write `y = a i = b i` and multiply by the central
  idempotent `e = Pi.single i 1`: then `e * a = e * b ∈ A ⊓ B = ⊥`, so `y = 0`.
* **Finiteness of `ι` is used exactly once**, for the pigeonhole: an infinite independent family of
  nonzero ideals of `∏ R i` has, for each member, *some* coordinate where it is nonzero
  (`PiIdeal.exists_proj_ne_bot`), and with finitely many coordinates one of them serves infinitely
  many members (`Finite.exists_infinite_fiber`).  Restricting to that subfamily and projecting
  gives an infinite independent family of nonzero ideals in a single factor.

The pigeonhole is precisely what breaks for an infinite index type, and the failure is as sharp as
possible: every **field** has uniform dimension `1`, but in `B = ∏_{n ∈ ℕ} 𝔽₂` the coordinate
ideals `(e_n)` are an infinite independent family of nonzero ideals — so `u.dim B = ∞`.  (Same
family as in `not_MP_11_P_85`.) -/

/-- A finite ring has finite uniform dimension: an independent family of nonzero submodules is
injective (`iSupIndep.injective`), and `Submodule R R` is finite. -/
theorem P_85_of_finite {R : Type u} [Ring R] [Finite R] : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  have _ : Finite (Submodule R R) :=
    Finite.of_injective (fun I : Submodule R R => (I : Set R)) SetLike.coe_injective
  exact not_injective_infinite_finite f (hind.injective hne)

/-- **Finite products — TRUE.** -/
@[dart_metaproperty]
theorem MP_5_P_85 : MP_5.{u} P_85 := by
  classical
  dsimp [MP_5, P_85, RingProperty.left]
  intro ι _ _ R _ hR
  rintro ⟨f, hne, hind⟩
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ι, ∀ n, PiIdeal.proj (f n) (F n) ≠ ⊥ :=
    ⟨fun n => (PiIdeal.exists_proj_ne_bot (hne n)).choose,
      fun n => (PiIdeal.exists_proj_ne_bot (hne n)).choose_spec⟩
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber F
  have _ : Infinite ↥(F ⁻¹' {i}) := hi
  set σ : ℕ ↪ ↥(F ⁻¹' {i}) := Infinite.natEmbedding _ with hσ
  have hginj : Function.Injective (fun k : ℕ => ((σ k : ℕ) : ℕ)) :=
    fun a b hab => σ.injective (Subtype.ext hab)
  refine hR i ⟨fun k => PiIdeal.proj (f (σ k : ℕ)) i, fun k => ?_, ?_⟩
  · have hk : F (σ k : ℕ) = i := (σ k).property
    have := hF (σ k : ℕ)
    rwa [hk] at this
  · exact (PiIdeal.iSupIndep_proj hind i).comp hginj

/-- **`∏_{n ∈ ℕ} 𝔽₂` has infinite uniform dimension**: the coordinate ideals `(e_n)` are an
infinite independent family of nonzero ideals. -/
theorem not_P_85_booleanWitness : ¬ P_85.left BooleanWitness.{u} := by
  intro h
  refine h ⟨fun n => Ideal.span {booleanWitnessIdem.{u} n}, booleanWitnessIdem_span_ne_bot, ?_⟩
  intro i
  have hsup : (⨆ j, ⨆ _ : j ≠ i, Ideal.span {booleanWitnessIdem.{u} j}) ≤
      booleanWitnessCoord.{u} i := by
    refine iSup₂_le fun j hj => ?_
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (booleanWitnessIdem_mem_coord hj))
  exact Disjoint.mono_right hsup
    (disjoint_iff.mpr (booleanWitnessIdem_span_inf_coord_eq_bot i))

/-! ### Polynomial rings (`MP_12`) — **TRUE**, see `MP_12_P_85` below -/

open Polynomial in
/-- **Polynomial rings.**  DART-unrecorded (`METAPROP_000012` has no record for `PROP_000085`).

> **Shock's theorem.**  `dim R = dim R[x₁, x₂, …]` for any (right, here left) finite dimensional
> ring `R`, in *any* number of indeterminates.  R. C. Shock, *Polynomial rings over finite
> dimensional rings*, Pacific J. Math. **42** (1972) 251–257, **Proposition 2.5**/**Theorem 2.6**.

Only the one-variable, one-directional half is needed here, and it is formalized (left-handed) as
`Shock.hasFiniteUniformDimension_polynomial` in `DartLean/Slop/ChainConditions/PolynomialUniform.lean`: take an
essential internal direct sum `E = L₁ ⊕ ⋯ ⊕ L_k` of uniform left ideals
(`exists_isUniformSum_isEssential`), transfer it coefficientwise by `K ↦ K[X]`
(`Shock.polyIdeal`), and observe that the transfer preserves uniformity of each summand
(Shock Prop. 2.4, `Shock.isUniformSubmodule_polyIdeal`), disjointness, sups, and essentiality of
the total (`Shock.isEssential_polyIdeal`).  Both of the last two rest on Shock's
"annihilator-equalising multiplier" Lemma 2.1/Prop. 2.2 (`Shock.exists_eqAnn`) and Lemma 2.3
(`Shock.mul_eq_zero_iff`).

Downstream consequences already used elsewhere in this column: Shock 2.6 is what makes `P_86`'s
`MP_12` failure *exactly* a failure of the annihilator conjunct (`not_MP_12_P_86`), and it is
also the route to `MP_12_P_105` and `MP_12_P_69`. -/
@[dart_metaproperty]
theorem MP_12_P_85 : MP_12 P_85 := by
  dsimp [MP_12, P_85, RingProperty.left]
  exact fun {R} _ h => Shock.hasFiniteUniformDimension_polynomial h

end DartLean
