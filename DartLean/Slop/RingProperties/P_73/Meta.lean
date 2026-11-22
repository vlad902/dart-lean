module

public import DartLean.RingMetaProperty
public import DartLean.Slop.RingProperties.P_73.Def
public import DartLean.Slop.Matrix.CornerMorita
public import DartLean.Slop.Products.PiCoordinateIdeal
public import DartLean.Slop.Matrix.Morita
public import DartLean.Slop.RingProperties.P_73.PolynomialIdeal
public import Mathlib.RingTheory.LocalProperties.Reduced
public import DartLean.Slop.Polynomial.PolynomialPowerSeriesPrime

@[expose] public section

namespace DartLean

/-! # Metaproperties of `P_73` (left nonsingular)

DART records exactly four positive metaproperties for `PROP_000073`: Morita invariance (`MP_1`),
matrix-stability (`MP_2`), the full-idempotent corner (`MP_8`), and polynomial extensions
(`MP_12`). All four are true, standard facts (Lam, *Lectures on Modules and Rings*, GTM 189), and
**all four are proved here**:

* `MP_2_P_73` is proved *directly*, with no Morita theory: `Z(Mₙ(R)) = Mₙ(Z(R))` (Lam (7.6)(4)),
  by testing essentiality of `l(a)` against `P73.columnIdeal K k`, the left ideal of matrices
  supported in column `k` with entries in a nonzero left ideal `K ≤ R`.
* `MP_8_P_73` is the full-idempotent corner, via `Corner.essentialIn_spanIdeal_of_essential`
  (`DartLean/Slop/Matrix/CornerMorita.lean`) and the `Re ⊕ R(1-e)` splitting.
* `MP_1_P_73` is then `MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) — exactly Lam's
  Corollary (18.35) route.
* `MP_12` (Lam's Example (7.14e), attributed to Shock) is a genuinely separate polynomial-ring
  argument (it is *not* a formal consequence of `MP_1`); see `polynomialIdeal` and `MP_12_P_73`.

**`MP_7 P_73` (arbitrary, non-full idempotent corner) is REFUTED.** Left
nonsingularity does not pass to `eRe` for a general idempotent: `R = [[k, B],[0, B]]` (triangular,
`B = k[x]/(x²)`) is left nonsingular but `e₂₂ R e₂₂ ≅ B` is not (`x` is a nonzero singular element).
This works for *any* `k`-algebra `B` in place of `k[x]/(x²)` — nonsingularity of a non-full corner
carries no information. **Formalized** as `not_MP_7_P_73` (`P_73/MetaRefutations.lean`,
witness `[[ℝ, R_49], [0, R_49]]`, `DartLean/Slop/Rings/R_100001/Def.lean`); it does not affect
`MP_8_P_73` below, which assumes `e` full. -/

namespace P73

open Matrix in
/-- The left ideal of `Mₙ(R)` consisting of the matrices supported in **column `k`** whose
entries lie in the left ideal `K` of `R`.  Left multiplication preserves both conditions:
`(c * m) i j = ∑ₚ c i p * m p j` vanishes for `j ≠ k` termwise, and lies in `K` for `j = k`
because `K` is a left ideal. -/
def columnIdeal {R : Type*} [Ring R] {n : ℕ} (K : Ideal R) (k : Fin n) :
    Ideal (Matrix (Fin n) (Fin n) R) where
  carrier := {m | (∀ i, m i k ∈ K) ∧ ∀ i j, j ≠ k → m i j = 0}
  zero_mem' := ⟨fun _ => K.zero_mem, fun _ _ _ => by simp⟩
  add_mem' {x y} hx hy :=
    ⟨fun i => K.add_mem (hx.1 i) (hy.1 i),
      fun i j hj => by rw [Matrix.add_apply, hx.2 i j hj, hy.2 i j hj, add_zero]⟩
  smul_mem' c x hx :=
    ⟨fun i => by
        rw [smul_eq_mul, Matrix.mul_apply]
        exact Submodule.sum_mem _ fun p _ => K.mul_mem_left _ (hx.1 p),
      fun i j hj => by
        rw [smul_eq_mul, Matrix.mul_apply]
        exact Finset.sum_eq_zero fun p _ => by rw [hx.2 p j hj, mul_zero]⟩

open Matrix in
theorem columnIdeal_ne_bot {R : Type*} [Ring R] {n : ℕ} {K : Ideal R} (hK : K ≠ ⊥) (k : Fin n) :
    columnIdeal K k ≠ ⊥ := by
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff K).mp hK
  refine (Submodule.ne_bot_iff _).mpr ⟨single k k c, ⟨fun i => ?_, fun i j hj => ?_⟩, ?_⟩
  · rcases eq_or_ne i k with rfl | hi
    · rwa [single_apply_same]
    · rw [single_apply_of_row_ne (Ne.symm hi)]; exact K.zero_mem
  · exact single_apply_of_col_ne _ _ (Ne.symm hj) _
  · intro h
    exact hc0 (by rw [← single_apply_same (i := k) (j := k) (c := c), h]; simp)

end P73

/-- **Matrix rings.**  `Mₙ(R)` is left nonsingular whenever `R` is — proved directly, without any
Morita theory (Lam, *Lectures on Modules and Rings*, (7.6)(4): `Z(Mₙ(R)) = Mₙ(Z(R))`).

Let `a ∈ Mₙ(R)` have essential left annihilator, and fix an entry `a k l`.  Testing essentiality
against `P73.columnIdeal K k` — the matrices supported in column `k` with entries in a nonzero
left ideal `K ≤ R` — produces a nonzero `b` with `b * a = 0` and `b` supported in column `k`.
Then `0 = (b * a) i₀ l = b i₀ k * a k l` for every `i₀` (the sum over `p` collapses to `p = k`),
and choosing `i₀` with `b i₀ k ≠ 0` exhibits a nonzero element of `l(a k l) ⊓ K`.  So `l(a k l)`
is essential and left nonsingularity of `R` gives `a k l = 0`. -/
@[dart_metaproperty]
theorem MP_2_P_73 : MP_2 P_73 := by
  dsimp [MP_2, P_73, RingProperty.left]
  intro R _ n _ hR a ha
  refine Matrix.ext fun k l => ?_
  simp only [Matrix.zero_apply]
  refine hR (a k l) fun K hK hcon => ?_
  obtain ⟨b, hbmem, hb0⟩ :=
    (Submodule.ne_bot_iff _).mp (ha (P73.columnIdeal K k) (P73.columnIdeal_ne_bot hK k))
  rw [Submodule.mem_inf] at hbmem
  obtain ⟨hbann, hbJ⟩ := hbmem
  rw [mem_leftAnnihilator_singleton] at hbann
  have hbJ' : (∀ i, b i k ∈ K) ∧ ∀ i j, j ≠ k → b i j = 0 := hbJ
  obtain ⟨i₀, j₀, hne⟩ : ∃ i j, b i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hb0 (Matrix.ext fun i j => by rw [h i j]; simp)
  have hj₀ : j₀ = k := by
    by_contra hc
    exact hne (hbJ'.2 i₀ j₀ hc)
  subst hj₀
  have hsum : ∑ p, b i₀ p * a p l = b i₀ j₀ * a j₀ l :=
    Finset.sum_eq_single j₀ (fun p _ hp => by rw [hbJ'.2 i₀ p hp, zero_mul])
      (fun hc => absurd (Finset.mem_univ j₀) hc)
  have hkey : b i₀ j₀ * a j₀ l = 0 := by
    rw [← hsum, ← Matrix.mul_apply, hbann]
    simp
  have hmem : b i₀ j₀ ∈ leftAnnihilator ({a j₀ l} : Set R) ⊓ K :=
    ⟨mem_leftAnnihilator_singleton.mpr hkey, hbJ'.1 i₀⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact hne hmem

/-- **The full-idempotent corner.**  For `y ∈ eRe` with `l_{eRe}(y)` essential, we show
`l_R(y)` is essential in all of `R`, and conclude `y = 0` from `hR`.

`Corner.essentialIn_spanIdeal_of_essential` gives `spanIdeal idem (l_{eRe}(y))` essential *in*
`Re = Ideal.span {e}` (a full-idempotent fact, using `Corner.eq_of_smul_eq`). Since
`spanIdeal idem (l_{eRe}(y)) ≤ l_R(y)` (elementary), essentiality is upward closed
(`IsEssentialIn.mono_left`) to give `l_R(y) ⊓ Re` essential in `Re`. Also `R(1-e) ≤ l_R(y)`
(elementary: `y = e*y` forces `(1-e)*y = 0`) and `R(1-e)` is trivially essential in itself, so
`(l_R(y) ⊓ Re) ⊔ R(1-e)` is essential in `Re ⊔ R(1-e) = R` (`IsEssentialIn.sup_disjoint`,
`DartLean.isCompl_span_singleton_idempotent` for the direct sum decomposition — true for *any* idempotent).
That sup is `≤ l_R(y)`, so `l_R(y)` itself is essential in `R` (`mono_left` again). -/
@[dart_metaproperty]
theorem MP_8_P_73 : MP_8 P_73 := by
  dsimp [MP_8, P_73, RingProperty.left]
  intro R _ e idem hfull hR y hy
  set K : Ideal idem.Corner := leftAnnihilator ({y} : Set idem.Corner) with hK
  have hEss : IsEssentialIn (Corner.spanIdeal idem K) (Ideal.span ({e} : Set R)) :=
    Corner.essentialIn_spanIdeal_of_essential idem hfull K hy
  have hsub : Corner.spanIdeal idem K ≤ leftAnnihilator ({y.val} : Set R) := by
    rw [Corner.spanIdeal, Ideal.span_le]
    rintro _ ⟨q, hq, rfl⟩
    rw [SetLike.mem_coe, mem_leftAnnihilator_singleton]
    have hqy : q * y = 0 := mem_leftAnnihilator_singleton.mp (SetLike.mem_coe.mp hq)
    have hmul : (q * y : idem.Corner).val = q.val * y.val := rfl
    have hzero : (0 : idem.Corner).val = 0 := rfl
    rw [← hmul, hqy, hzero]
  have hcomp : Ideal.span ({(1 : R) - e} : Set R) ≤ leftAnnihilator ({y.val} : Set R) := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_leftAnnihilator_singleton]
    have hey : e * y.val = y.val := ((Subsemigroup.mem_corner_iff idem).1 y.property).1
    rw [sub_mul, one_mul, hey, sub_self]
  have hdirect := DartLean.isCompl_span_singleton_idempotent idem
  have hstep1 : IsEssentialIn (leftAnnihilator ({y.val} : Set R) ⊓ Ideal.span ({e} : Set R))
      (Ideal.span ({e} : Set R)) :=
    hEss.mono_left (le_inf hsub hEss.le) inf_le_right
  have hstep2 : IsEssentialIn (Ideal.span ({(1 : R) - e} : Set R))
      (Ideal.span ({(1 : R) - e} : Set R)) :=
    ⟨le_refl _, fun L hL hL0 hcon => hL0 (by rwa [inf_eq_right.mpr hL] at hcon)⟩
  have hstep3 := hstep1.sup_disjoint hstep2 hdirect.disjoint
  rw [codisjoint_iff.mp hdirect.codisjoint] at hstep3
  have hfinal : IsEssentialIn (leftAnnihilator ({y.val} : Set R)) ⊤ :=
    hstep3.mono_left (sup_le inf_le_left hcomp) le_top
  exact Subtype.ext (hR y.val (isEssentialIn_top_iff.mp hfinal))

/-- **Morita invariance.** Lam, *Lectures on Modules and Rings* (GTM 189), p. 482 (the paragraph
before Corollary (18.6)), lists "right nonsingular" explicitly among the properties that are
Morita invariant, and Exercise 18.2 (p. 492) asks the reader to show it directly ("...deduce that
`R` being right nonsingular is a Morita invariant property").

`MP_1_of_MP_2_and_MP_8` (`DartLean/Slop/Matrix/Morita.lean`) reduces this to `MP_2_P_73` (matrix rings,
proved directly above) plus `MP_8_P_73` (full-idempotent corners), which is exactly Lam's
Corollary (18.35) route. -/
@[dart_metaproperty]
theorem MP_1_P_73 : MP_1 P_73 := MP_1_of_MP_2_and_MP_8 MP_2_P_73 MP_8_P_73

/-! ### Polynomial extensions (`MP_12`)

The one ingredient beyond `DartLean/Slop/Annihilators/Singular.lean` is `polynomialIdeal K = K[X]`
(`RingProperties/P_73/PolynomialIdeal.lean`), the left ideal of `R[X]` consisting of the
polynomials all of whose coefficients lie in the left ideal `K` of `R`.  Testing essentiality of
`l(f)` in `R[X]` against these ideals converts it, via leading coefficients, into essentiality of
`l(lc f)` back in `R`. -/

open Polynomial in
/-- **Shock's theorem, the nonsingular direction** (Lam, *Lectures on Modules and Rings*,
Example (7.14e), p. 252, attributed to R. C. Shock, "Polynomial rings over finite dimensional
rings", Pacific J. Math. **42** (1972), 251-257, Theorem 2.7): if `R` is left nonsingular then so
is `R[X]`.

The proof is the leading-coefficient half of Shock's `Z(R[x]) = Z(R)[x]`, and needs no hypothesis
on `R` until the very last step: for *any* `f : R[X]` with `l(f)` essential in `R[X]`, the leading
coefficient of `f` has essential left annihilator in `R`.  Indeed, given a nonzero left ideal
`K ≤ R`, the left ideal `K[X] ≤ R[X]` is nonzero, so essentiality supplies a nonzero
`g ∈ l(f) ⊓ K[X]`; reading off the coefficient of `g * f = 0` in degree
`deg g + deg f` (`Polynomial.coeff_mul_degree_add_degree`) gives
`lc g * lc f = 0` with `0 ≠ lc g ∈ K`, i.e. `K` meets `l(lc f)` nontrivially.  Left
nonsingularity of `R` then forces `lc f = 0`, i.e. `f = 0`. -/
@[dart_metaproperty]
theorem MP_12_P_73 : MP_12 P_73 := by
  dsimp [MP_12, P_73, RingProperty.left]
  intro R _ hR f hf
  -- It suffices to see that the leading coefficient of `f` has an essential left annihilator.
  by_contra hf0
  refine leadingCoeff_ne_zero.mpr hf0 (hR f.leadingCoeff fun K hK hcon => ?_)
  -- Essentiality of `l(f)` in `R[X]`, tested against the nonzero left ideal `K[X]`.
  obtain ⟨g, ⟨hgf, hgK⟩, hg0⟩ :=
    (Submodule.ne_bot_iff _).mp (hf (polynomialIdeal K) (polynomialIdeal_ne_bot hK))
  rw [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hgf
  rw [SetLike.mem_coe, mem_polynomialIdeal] at hgK
  -- The top coefficient of `g * f = 0` is `lc g * lc f`.
  have hlc : g.leadingCoeff * f.leadingCoeff = 0 := by
    rw [← coeff_mul_degree_add_degree, hgf, coeff_zero]
  have hmem : g.leadingCoeff ∈ leftAnnihilator ({f.leadingCoeff} : Set R) ⊓ K :=
    ⟨mem_leftAnnihilator_singleton.mpr hlc, hgK g.natDegree⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact leadingCoeff_ne_zero.mpr hg0 hmem

/-! ### The centre (`MP_10`)

DART-unrecorded (`METAPROP_000010` has no record for `PROP_000073`).

The whole content is that **a left nonsingular ring has no nonzero central nilpotent**, i.e.
`Z(R)` is *reduced*; the converse implication "a reduced (here: commutative reduced) ring is left
nonsingular" is already in the repo as `isLeftNonsingular_of_isReduced` (Lam, *Lectures on Modules
and Rings*, GTM **189**, 7.7), and for a **commutative** ring the two conditions coincide: `A` is
nonsingular iff `A` is reduced (if `a² = 0` and `a ≠ 0` then for any `0 ≠ b` either `ab = 0` or
`ab` is a nonzero element of `(b) ⊓ l(a)`, so `l(a)` is essential).

Centrality is exactly what makes the argument run: for `z` central with `z² = 0` and any nonzero
left ideal `K`, pick `0 ≠ b ∈ K`; if `bz = 0` then `b ∈ l(z) ⊓ K`, and otherwise
`bz = zb = z • b` still lies in `K` — *this* step is what fails for a non-central `z`, and it is
why `M₂(k)` (nonsingular, with `E₁₂² = 0`) is no obstruction. -/

/-- **A central square-zero element of a left nonsingular ring is zero.**

`l(z)` is essential: given a nonzero left ideal `K` and `0 ≠ b ∈ K`, either `b * z = 0` — and then
`b` itself lies in `l(z) ⊓ K` — or `b * z = z * b = z • b` is a nonzero member of `K` which is
killed on the right by `z` (as `z * z = 0`). -/
theorem eq_zero_of_isCentral_mul_self_eq_zero {R : Type*} [Ring R] (hns : IsLeftNonsingular R)
    {z : R} (hzc : ∀ r : R, r * z = z * r) (hz2 : z * z = 0) : z = 0 := by
  refine hns z fun K hK hbot => ?_
  obtain ⟨b, hbK, hb0⟩ := (Submodule.ne_bot_iff _).mp hK
  by_cases hbz : b * z = 0
  · refine hb0 ?_
    have : b ∈ leftAnnihilator ({z} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr hbz, hbK⟩
    rw [hbot, Submodule.mem_bot] at this
    exact this
  · refine hbz ?_
    have hmemK : b * z ∈ K := by
      have := K.smul_mem z hbK
      rw [smul_eq_mul, ← hzc b] at this
      exact this
    have : b * z ∈ leftAnnihilator ({z} : Set R) ⊓ K :=
      ⟨mem_leftAnnihilator_singleton.mpr (by rw [mul_assoc, hz2, mul_zero]), hmemK⟩
    rw [hbot, Submodule.mem_bot] at this
    exact this

/-- **The centre of a left nonsingular ring is reduced.** -/
theorem isReduced_center_of_isLeftNonsingular {R : Type*} [Ring R] (hns : IsLeftNonsingular R) :
    IsReduced (Subring.center R) := by
  refine DartLean.DuoDistributive.isReduced_of_sq fun x hx => ?_
  have hx' : (x : R) * (x : R) = 0 := by
    have := congrArg (Subtype.val (p := fun y => y ∈ Subring.center R)) hx
    simpa using this
  have hz := eq_zero_of_isCentral_mul_self_eq_zero hns
    (z := (x : R)) (fun r => Subring.mem_center_iff.mp x.property r) hx'
  exact Subtype.ext (by simpa using hz)

/-- **The centre.**  DART-unrecorded (`METAPROP_000010` has no record for `PROP_000073`).

`Z(R)` is reduced (`isReduced_center_of_isLeftNonsingular`), and a reduced ring is left
nonsingular (`isLeftNonsingular_of_isReduced`, Lam GTM **189**, 7.7). Since `Z(R)` is commutative
the two conditions are in fact equivalent there, so this is the sharp statement.

Not degenerate: the hypothesis is genuinely used — `k[x]/(x²)` is a commutative ring whose centre
is itself and which is *not* nonsingular, and it is of course not left nonsingular either. -/
@[dart_metaproperty]
theorem MP_10_P_73 : MP_10 P_73 := by
  dsimp [MP_10, P_73, RingProperty.left]
  intro R _ h
  exact isLeftNonsingular_of_isReduced (isReduced_center_of_isLeftNonsingular h)


/-! ### Localizations (`MP_9`) -/

/-- **The commutative shadow of "left nonsingular" is "reduced".**  One direction: every element
of a commutative ring is central, so `eq_zero_of_isCentral_mul_self_eq_zero` kills every square-zero
element and `DartLean.DuoDistributive.isReduced_of_sq` finishes.  (The converse is
`isLeftNonsingular_of_isReduced`, Lam GTM **189** 7.7.) -/
theorem isReduced_of_isLeftNonsingular_of_comm {R : Type*} [CommRing R]
    (hns : IsLeftNonsingular R) : IsReduced R :=
  DartLean.DuoDistributive.isReduced_of_sq fun x hx =>
    eq_zero_of_isCentral_mul_self_eq_zero hns (fun r => mul_comm r x) hx

/-- **Localizations.**  DART-unrecorded (`METAPROP_000009` has no record for `PROP_000073`).

Pure "commutative shadow": over a commutative ring nonsingular **is** reduced (both directions
above), and reducedness localizes for free — Mathlib registers `IsReduced (Localization S)` as an
instance (`isReduced_localizationPreserves`), which is also how `MP_9_P_10` is proved.  Lam,
*Lectures on Modules and Rings*, GTM **189**, §7. -/
@[dart_metaproperty]
theorem MP_9_P_73 : MP_9 P_73 := by
  dsimp [MP_9, P_73, RingProperty.left]
  intro R _ S _ h
  have : IsReduced R := isReduced_of_isLeftNonsingular_of_comm h
  exact isLeftNonsingular_of_isReduced (inferInstance : IsReduced (Localization S))

/-! ## Products (`MP_5` / `MP_6`)

DART-unrecorded (`METAPROP_000005`/`METAPROP_000006` have no record for `PROP_000073`).  **True for arbitrary products.**

This is the classical `Z(∏ᵢ Mᵢ) = ∏ᵢ Z(Mᵢ)` (Goodearl, *Ring Theory: Nonsingular Rings and
Modules*, Dekker (1976), §1), and it needs no finiteness because the two ingredients are both
coordinatewise for an arbitrary index type:

* the left annihilator of a *tuple* is the product of the coordinate annihilators
  (`PiCoord.leftAnnihilator_singleton_eq_pi`, from `PiIdeal.leftAnnihilator_eq_pi`);
* an ideal of the form `Ideal.pi A` is essential in `∏ᵢRᵢ` only if every `A i` is essential in
  `R i` (`PiCoord.isEssential_coord`) — test `A i` against `PiSocle.singleI i K`.

Note the contrast with the general-ideal obstruction that blocks `MP_6` elsewhere: the ideal being tested here is *already* a product, because it is an annihilator, so
`PiIdeal.pi_proj_eq` (and its `Finite ι`) is never invoked. -/

/-- **`MP_6` is TRUE for `P_73`**: an arbitrary product of left nonsingular rings is left
nonsingular. -/
@[dart_metaproperty]
theorem MP_6_P_73 : MP_6.{u} P_73 := by
  dsimp [MP_6, P_73, RingProperty.left]
  intro ι _ R _ hR x hx
  rw [PiCoord.leftAnnihilator_singleton_eq_pi] at hx
  exact funext fun i => hR i (x i) (PiCoord.isEssential_coord hx i)

/-- **`MP_5` is TRUE for `P_73`**, a free specialization of `MP_6_P_73`. -/
@[dart_metaproperty]
theorem MP_5_P_73 : MP_5.{u} P_73 := MP_5_of_MP_6 MP_6_P_73


/-! ### Power series rings (`MP_14`) — TRUE

DART-unrecorded (`METAPROP_000014` has no record for `PROP_000073`).  The exact power-series mirror of Shock's polynomial theorem `MP_12_P_73`
above: read the *lowest* nonvanishing coefficient of a power series where the polynomial argument
reads the leading one.

The only new ingredient is `powerSeriesIdeal K = K⟦X⟧`, the left ideal of `R⟦X⟧` consisting of the
series all of whose coefficients lie in the left ideal `K ≤ R`; `powerSeries_coeff_mul_of_lt_eq_zero`
(`DartLean/Slop/Polynomial/PolynomialPowerSeriesPrime.lean`) supplies the bottom-coefficient product rule
`coeff (m + n) (g * f) = coeff m g * coeff n f` when `g` vanishes below `m` and `f` below `n`.
No commutativity, no completeness and no Noetherian hypothesis is used, and — as for `MP_12` — the
hypothesis on `R` is only needed in the very last step.

For the record, this is a rare *positive* `MP_14` cell outside the `R ⧸ J(R)` family, and it
contrasts sharply with the neighbouring `MP_14` failures for the whole injectivity family: nonsingularity constrains annihilators from *below*, where the bottom coefficient of a
power series lives, rather than asking a one-sided ideal to be a summand. -/

open PowerSeries in
/-- `K⟦X⟧`: for a left ideal `K` of `R`, the power series all of whose coefficients lie in `K`
form a left ideal of `R⟦X⟧`.  Power-series mirror of `polynomialIdeal`. -/
def powerSeriesIdeal {R : Type*} [Ring R] (K : Ideal R) : Ideal R⟦X⟧ where
  carrier := {p : R⟦X⟧ | ∀ n, coeff n p ∈ K}
  zero_mem' n := by simp
  add_mem' hp hq n := by simpa using K.add_mem (hp n) (hq n)
  smul_mem' c p hp n := by
    rw [smul_eq_mul, PowerSeries.coeff_mul]
    exact Submodule.sum_mem _ fun ij _ => K.mul_mem_left _ (hp ij.2)

open PowerSeries in
@[simp] theorem mem_powerSeriesIdeal {R : Type*} [Ring R] {K : Ideal R} {p : R⟦X⟧} :
    p ∈ powerSeriesIdeal K ↔ ∀ n, coeff n p ∈ K := Iff.rfl

open PowerSeries in
/-- `K⟦X⟧` is nonzero as soon as `K` is: a nonzero constant series of `K` sits in it. -/
theorem powerSeriesIdeal_ne_bot {R : Type*} [Ring R] {K : Ideal R} (hK : K ≠ ⊥) :
    powerSeriesIdeal K ≠ ⊥ := by
  obtain ⟨k, hk, hk0⟩ := (Submodule.ne_bot_iff K).mp hK
  refine (Submodule.ne_bot_iff _).mpr ⟨PowerSeries.C k, fun n => ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn
    · simpa using hk
    · simp [PowerSeries.coeff_C, hn]
  · intro h0
    exact hk0 (by simpa using congrArg (PowerSeries.coeff 0) h0)

open PowerSeries in
/-- The least index at which a nonzero power series is nonzero exists. -/
theorem exists_coeff_ne_zero_powerSeries {R : Type*} [Ring R] {f : R⟦X⟧} (hf : f ≠ 0) :
    ∃ n, coeff n f ≠ 0 := by
  by_contra hn
  simp only [not_exists, not_not] at hn
  exact hf (PowerSeries.ext fun n => by simp [hn n])

open PowerSeries in
/-- **`R` left nonsingular ⟹ `R⟦X⟧` left nonsingular.**  Bottom-coefficient mirror of Shock's
theorem (`MP_12_P_73`): given `f : R⟦X⟧` with `l(f)` essential in `R⟦X⟧`, let `n` be the least
index with `a := coeff n f ≠ 0`.  For a nonzero left ideal `K ≤ R`, the left ideal `K⟦X⟧` of
`R⟦X⟧` is nonzero, so essentiality supplies a nonzero `g ∈ l(f) ⊓ K⟦X⟧`; if `m` is the least index
with `b := coeff m g ≠ 0`, then reading off the coefficient of `g * f = 0` in degree `m + n` gives
`b * a = 0` with `0 ≠ b ∈ K`, i.e. `K` meets `l(a)` nontrivially.  Left nonsingularity of `R` then
forces `a = 0`, a contradiction. -/
@[dart_metaproperty]
theorem MP_14_P_73 : MP_14 P_73 := by
  dsimp [MP_14, P_73, RingProperty.left]
  intro R _ hR f hf
  classical
  by_contra hf0
  have hex := exists_coeff_ne_zero_powerSeries hf0
  have hlow : ∀ i < Nat.find hex, coeff i f = 0 := fun i hi => not_not.mp (Nat.find_min hex hi)
  refine Nat.find_spec hex (hR (coeff (Nat.find hex) f) fun K hK hcon => ?_)
  obtain ⟨g, ⟨hgf, hgK⟩, hg0⟩ :=
    (Submodule.ne_bot_iff _).mp (hf (powerSeriesIdeal K) (powerSeriesIdeal_ne_bot hK))
  rw [SetLike.mem_coe, mem_leftAnnihilator_singleton] at hgf
  rw [SetLike.mem_coe, mem_powerSeriesIdeal] at hgK
  have hexg := exists_coeff_ne_zero_powerSeries hg0
  have hlowg : ∀ j < Nat.find hexg, coeff j g = 0 := fun j hj => not_not.mp (Nat.find_min hexg hj)
  have hprod : coeff (Nat.find hexg) g * coeff (Nat.find hex) f = 0 := by
    have h2 := congrArg (coeff (Nat.find hexg + Nat.find hex)) hgf
    rw [powerSeries_coeff_mul_of_lt_eq_zero hlowg hlow] at h2
    simpa using h2
  have hmem : coeff (Nat.find hexg) g ∈
      leftAnnihilator ({coeff (Nat.find hex) f} : Set R) ⊓ K :=
    ⟨mem_leftAnnihilator_singleton.mpr hprod, hgK _⟩
  rw [hcon, Submodule.mem_bot] at hmem
  exact Nat.find_spec hexg hmem

/-- **`MP_11` (locality) holds for `P_73`** (nonsingular), DART-unrecorded.  For a
commutative ring nonsingular ⟺ reduced (`eq_zero_of_isCentral_mul_self_eq_zero`,
`isLeftNonsingular_of_isReduced`), and reducedness descends from the maximal stalks
(`isReduced_ofLocalizationMaximal`). -/
@[dart_metaproperty]
theorem MP_11_P_73.{u} : MP_11.{u} P_73 := by
  intro R _ _ H
  refine isLeftNonsingular_of_isReduced ?_
  refine isReduced_ofLocalizationMaximal R fun J hJ => ?_
  have hns : IsLeftNonsingular (Localization.AtPrime J) := @H J hJ.isPrime
  exact DartLean.DuoDistributive.isReduced_of_sq fun z hz =>
    eq_zero_of_isCentral_mul_self_eq_zero hns (fun r => mul_comm r z) hz

end DartLean
