module

public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_88.Def
public import DartLean.Slop.RingProperties.P_93.Def
public import DartLean.Slop.FreeAlgebra.WeakAlgorithm
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
public import Mathlib.Algebra.Group.UniqueProds.Basic

@[expose] public section

/-!
# Cohn's transfinite weak algorithm

This file develops the definitions of P. M. Cohn's **transfinite weak algorithm**
(*Free Ideal Rings and Localization in General Rings*, CUP 2006, §2.10,
pp. 171–175) and states his Theorem 2.10.3, the source of `RING_000120`.

Cohn introduces it precisely because it is *not* left–right symmetric:

> "*in defining the weak algorithm we used the additivity of the values `v(x)` in an essential
> way, and so were limited to `ℕ`. Nevertheless, the definition of the weak algorithm can be
> modified so as to apply to ordinal-valued functions. The resulting notion is not left–right
> symmetric (in contrast to the ordinary weak algorithm); this makes it suited for studying
> rings that lack left–right symmetry in some respect.*" (p. 171)

So the value function `w` takes values in the ordinals rather than in `ℕ`, and **additivity of
`v` is given up**: `T.3` below only asks `w(ab) ≥ w(a)`, in place of `v(ab) ≤ v a + v b`.  This
is the essential difference from `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean`, which has Cohn's *ordinary*
(`ℕ`-valued, filtration-based) weak algorithm and which therefore **cannot** see `RING_000120`.

## Side convention

Cohn writes everything on the right: `w(ab) ≥ w(a)`, right `w`-dependence
`w(a − ∑ aᵢbᵢ) < w(a)`, and the conclusion is that *right* ideals are free.  As in
`WeakAlgorithm.lean`, the development below is the **mirror image** — `Ideal R` is Mathlib's
*left* ideal and this repository formalizes one-sided properties left-handedly — so `T.3` reads
`w(b * a) ≥ w(a)` and `LeftDepOn` puts the coefficients on the left.  Unlike
`Filtration.op` there is **no** `TransfiniteDegree.op`: `T.3` is not symmetric under reversing
products, which is exactly Cohn's point (see the section "There is no `TransfiniteDegree.op`").

Note the one place where the mirror is *not* applied: Theorem 2.10.3 (`P_93_right_monoidAlgebra`)
is stated with Cohn's own literal sides, because DART's rule side codes are transcribed
literally — a conical rigid monoid with **right** `ACC₁` gives a **right** fir.

## Main definitions

* `DartLean.TransfiniteDegree R` — Cohn's `T.1`–`T.3` (mirrored), with values in
  `WithBot Ordinal` (`⊥` is Cohn's `w(0) = −1`).
* `TransfiniteDegree.LeftDepOn`, `.LeftDep`, `.StronglyLeftDep` — Cohn's (1), the displayed
  definition of a `w`-dependent family, and strong dependence.
* `TransfiniteDegree.HasTransfiniteWeakAlgorithm` — "any right `w`-dependent family is strongly
  right `w`-dependent", mirrored.
* `DartLean.IsConicalMonoid`, `DartLean.IsRigidMonoid`, `DartLean.MonoidRightACC1` — the three
  hypotheses of Theorem 2.10.3 (Cohn 2006 §0.7 p. 32 and §0.1 p. 8 for the first two).

* `DartLean.IsCohnMonoid` — the three hypotheses bundled as a class, so that the well-order on
  each lower segment of `S` can be an instance.
* `DartLean.Cohn.mdeg` — Cohn's transfinite degree on `S` (p. 173): the order type of the strict
  lower segment of `s` for left divisibility.
* `DartLean.Cohn.adeg` — its extension to `kS` (p. 173), `max` over the support.
* `DartLean.Cohn.opDegree` — `adeg` packaged as a `TransfiniteDegree (kS)ᵐᵒᵖ`, so that this
  file's mirrored `T.3` unfolds to Cohn's own right-handed `w (a b) ≥ w a` on `kS`.

## Main results

* `DartLean.TransfiniteDegree.free_of_hasTransfiniteWeakAlgorithm` — **Cohn's Theorem 2.10.1**
  (p. 172), mirrored: a ring with a transfinite left degree satisfying the transfinite left weak
  algorithm has all left ideals free.  Proved.
* `DartLean.Cohn.mdeg_mul` — `mdeg (c * u) = mdeg c + mdeg u`, the sharp form of Cohn's (4) and
  (5).  Proved.
* `DartLean.Cohn.adeg_le_adeg_mul` — **`T.3`** for `kS` (p. 173).  Proved.
* `DartLean.Cohn.adeg_mul` — **`adeg` is additive**, `w (a b) = w a + w b`.  A lemma Cohn never
  states, and strictly stronger than his `T.3`; it is what makes §2.10 repairable, and by itself it
  already gives ACC on principal right ideals (`DartLean.Cohn.wellFoundedGT_isPrincipal_op`,
  `DartLean.P_88_right_monoidAlgebra`) with no appeal to the weak algorithm.  Proved.
* `DartLean.Cohn.ltrans` and `DartLean.Cohn.adeg_ltrans_mul_sub_lt` — left transductions and
  **Cohn's Lemma 2.10.2(i)** (p. 173), `(a b)* = a b*` up to terms of degree `< w a`.  Proved.
* `DartLean.Cohn.exists_dep_of_relation` and
  `DartLean.Cohn.hasTransfiniteWeakAlgorithm_opDegree` — the transfinite weak algorithm for `kS`
  (Cohn pp. 173–174: Lemma 2.10.2(ii) and the argument around (9)).  Proved, but **not** by
  Cohn's own argument: his displayed coefficients do *not* satisfy the side conditions of his own
  definition (1) of `w`-dependence (explicit counterexample in the section "Steps 9–10" below),
  and the repair is a well-founded induction on `maxᵢ w (aᵢ bᵢ)` using `adeg_mul` and only
  *strict* right cancellation of ordinal addition.
* `DartLean.P_93_right_monoidAlgebra` — **Cohn's Theorem 2.10.3** (p. 174): *"Let `S` be a
  conical rigid monoid with right `ACC₁`. Then the monoid algebra `kS` satisfies the right
  transfinite weak algorithm relative to the partial ordering by left divisibility, and hence
  is a right fir."*  Reduced to the previous item; the `InvariantBasisNumber` half is proved
  outright, from the augmentation `kS → k`.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- A **transfinite (left) degree function** on a ring, Cohn's `T.1`–`T.3`
(Cohn 2006 §2.10 p. 171), mirrored to the left:

* `T.1`: `w` maps `R×` to a section of the ordinals, `w 1 = 0`, `w 0 = −1` (here `⊥`);
* `T.2`: `w (a − b) ≤ max (w a) (w b)`;
* `T.3`: `w (b * a) ≥ w a` for `b ≠ 0` (Cohn: `w(ab) ≥ w(a)` for `b ∈ R×`).

`T.3` already forces `R` to be an integral domain (Cohn, loc. cit.). -/
structure TransfiniteDegree (R : Type u) [Ring R] where
  /-- The ordinal-valued degree. -/
  deg : R → WithBot Ordinal.{u}
  /-- `T.1`, first half: only `0` has degree `−1`. -/
  deg_eq_bot : ∀ x : R, deg x = ⊥ ↔ x = 0
  /-- `T.1`, second half. -/
  deg_one : deg 1 = ((0 : Ordinal.{u}) : WithBot Ordinal.{u})
  /-- `T.2`. -/
  deg_sub_le : ∀ x y : R, deg (x - y) ≤ max (deg x) (deg y)
  /-- `T.3`, mirrored: left multiplication by a non-zero element does not lower the degree. -/
  le_deg_mul : ∀ {b : R}, b ≠ 0 → ∀ a : R, deg a ≤ deg (b * a)

namespace TransfiniteDegree

variable (w : TransfiniteDegree R)

@[simp] theorem deg_zero : w.deg 0 = ⊥ := (w.deg_eq_bot 0).2 rfl

theorem deg_ne_bot {x : R} (hx : x ≠ 0) : w.deg x ≠ ⊥ := fun h => hx ((w.deg_eq_bot x).1 h)

theorem eq_zero_of_deg_eq_bot {x : R} (hx : w.deg x = ⊥) : x = 0 := (w.deg_eq_bot x).1 hx

@[simp] theorem deg_neg (x : R) : w.deg (-x) = w.deg x := by
  refine le_antisymm ?_ ?_
  · simpa using w.deg_sub_le 0 x
  · simpa using w.deg_sub_le 0 (-x)

theorem deg_add_le (x y : R) : w.deg (x + y) ≤ max (w.deg x) (w.deg y) := by
  simpa using w.deg_sub_le x (-y)

include w in
/-- **`T.3` makes `R` a domain** (Cohn 2006 p. 171: "*From `T.3` it follows that `R`
must be an integral domain*"): if `b ≠ 0` and `a ≠ 0` then `w (b * a) ≥ w a > ⊥`. -/
theorem noZeroDivisors : NoZeroDivisors R where
  eq_zero_or_eq_zero_of_mul_eq_zero {b a} h := by
    by_contra hcon
    push Not at hcon
    obtain ⟨hb, ha⟩ := hcon
    have h1 : w.deg a ≤ w.deg (b * a) := w.le_deg_mul hb a
    rw [h, w.deg_zero, le_bot_iff] at h1
    exact w.deg_ne_bot ha h1

/-! ### There is no `TransfiniteDegree.op`

`WeakAlgorithm.lean` has `Filtration.op`, because Cohn's axioms `V.1`–`V.4` for an ordinary
filtration are left–right symmetric (`v (x * y) ≤ v x + v y` is symmetric under reversing
products, `+` being commutative).  **`T.3` is not**: reversing products turns
`w (b * a) ≥ w a` into `w (a * b) ≥ w a`, a genuinely different condition.  That asymmetry is
the entire reason Cohn introduces the transfinite weak algorithm (p. 171: "*the resulting notion
is not left–right symmetric … this makes it suited for studying rings that lack left–right
symmetry*"), and it is why `RING_000120` can be a right fir without being a left fir.  So the
two sides must be carried separately: Theorem 2.10.3 below is stated with Cohn's own (right)
sides rather than mirrored through `Rᵐᵒᵖ`. -/

/-! ## Dependence

Cohn's definitions on p. 171, mirrored.  Note that — `w` not being additive — the side
conditions are on `w (bᵢ * aᵢ)`, **not** on `w bᵢ + w aᵢ` as in `WeakAlgorithm.lean`. -/

/-- Cohn (1) of Cohn 2006 §2.10 p. 171, mirrored: `a` is **left `w`-dependent** on the
family `u` if `a = 0`, or there are coefficients `c` with
`w (a − ∑ cᵢ * uᵢ) < w a` and `w (cᵢ * uᵢ) ≤ w a` for every `i`. -/
def LeftDepOn {ι : Type u} [Fintype ι] (a : R) (u : ι → R) : Prop :=
  a = 0 ∨ ∃ c : ι → R, w.deg (a - ∑ i, c i * u i) < w.deg a ∧
    ∀ i, w.deg (c i * u i) ≤ w.deg a

/-- Cohn's displayed definition on p. 171, mirrored: the family `u` is **left `w`-dependent** if
some `uᵢ` is `0`, or `w (∑ cᵢ uᵢ) < maxᵢ w (cᵢ uᵢ)` for some coefficients `c`. -/
def LeftDep {ι : Type u} [Fintype ι] (u : ι → R) : Prop :=
  (∃ i, u i = 0) ∨ ∃ c : ι → R,
    w.deg (∑ i, c i * u i) < Finset.univ.sup fun i => w.deg (c i * u i)

/-- Cohn's **strong left `w`-dependence** ("*strong right `w`-dependence is defined as for
degree-functions*", p. 172): however the family is listed in weakly increasing degree, some
member is left `w`-dependent on its predecessors.  A listing is encoded by an injective
`σ : ι → ℕ` with `w (u i) < w (u j) → σ i < σ j`. -/
def StronglyLeftDep {ι : Type u} [Fintype ι] (u : ι → R) : Prop :=
  ∀ σ : ι → ℕ, Function.Injective σ → (∀ i j, w.deg (u i) < w.deg (u j) → σ i < σ j) →
    ∃ i, w.LeftDepOn (u i) fun j => if σ j < σ i then u j else 0

/-- Cohn's **transfinite weak algorithm** (Cohn 2006 §2.10 p. 172): *"A ring with a
transfinite right degree `w` is said to satisfy the transfinite right weak algorithm if any
right `w`-dependent family is strongly right `w`-dependent."*  Mirrored to the left. -/
def HasTransfiniteWeakAlgorithm : Prop :=
  ∀ (ι : Type u) [Fintype ι] (u : ι → R), w.LeftDep u → w.StronglyLeftDep u

end TransfiniteDegree

/-- A finite set `t` on which a `Γ`-valued function `d` attains its maximum at `x ∈ t` can be
listed so that `d` is weakly increasing along the listing and `x` comes **last**; the listing is
encoded by the position function `σ`.  (This is `Filtration.exists_listing_last` of
`DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean` with the value group left general, so that it serves both the
`WithBot ℕ` and the `WithBot Ordinal` degree.) -/
theorem exists_listing_last_of {α Γ : Type*} [LinearOrder Γ] (d : α → Γ)
    {t : Finset α} {x : α} (hxt : x ∈ t) (hmax : ∀ s ∈ t, d s ≤ d x) :
    ∃ σ : ↥t → ℕ, Function.Injective σ ∧
      (∀ j j' : ↥t, d (j : α) < d (j' : α) → σ j < σ j') ∧
      (∀ j : ↥t, (j : α) ≠ x → σ j < σ ⟨x, hxt⟩) := by
  classical
  set X : ↥t := ⟨x, hxt⟩ with hX
  have hXne : ∀ j : ↥t, (j : α) ≠ x ↔ j ≠ X := fun j =>
    ⟨fun h hj => h (by rw [hj]), fun h hj => h (Subtype.ext hj)⟩
  set K := t.card + 1 with hK
  set dr : ↥t → ℕ := fun j => {s ∈ t | d s < d (j : α)}.card with hdr
  set ix : ↥t → ℕ := Function.update (fun j => (t.equivFin j : ℕ)) X t.card with hix
  have hix_X : ix X = t.card := Function.update_self _ _ _
  have hix_ne : ∀ j : ↥t, j ≠ X → ix j = (t.equivFin j : ℕ) := fun j hj =>
    Function.update_of_ne hj _ _
  have hix_lt : ∀ j : ↥t, j ≠ X → ix j < t.card := fun j hj => by
    rw [hix_ne j hj]; exact (t.equivFin j).isLt
  have hix_le : ∀ j, ix j ≤ t.card := by
    intro j
    by_cases h : j = X
    · rw [h, hix_X]
    · exact le_of_lt (hix_lt j h)
  have hix_inj : Function.Injective ix := by
    intro j j' hjj'
    by_cases h : j = X
    · by_cases h' : j' = X
      · rw [h, h']
      · exact absurd (by rw [← hix_X, ← h]; exact hjj' : t.card = ix j')
          (Nat.ne_of_gt (hix_lt j' h'))
    · by_cases h' : j' = X
      · exact absurd (by rw [← hix_X, ← h']; exact hjj'.symm : t.card = ix j)
          (Nat.ne_of_gt (hix_lt j h))
      · rw [hix_ne j h, hix_ne j' h'] at hjj'
        exact t.equivFin.injective (Fin.val_injective hjj')
  have hdr_mono : ∀ j j' : ↥t, d (j : α) < d (j' : α) → dr j < dr j' := by
    intro j j' hlt
    refine Finset.card_lt_card ⟨fun s hs => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, hs.2.trans hlt⟩
    · have hmem : (j : α) ∈ {s ∈ t | d s < d (j : α)} :=
        hsub (by simp only [Finset.mem_filter]; exact ⟨j.property, hlt⟩)
      simp only [Finset.mem_filter] at hmem
      exact absurd hmem.2 (lt_irrefl _)
  have hdr_eq : ∀ j j' : ↥t, d (j : α) = d (j' : α) → dr j = dr j' := by
    intro j j' h
    simp only [hdr, h]
  set σ : ↥t → ℕ := fun j => K * dr j + ix j with hσ
  have hσlt : ∀ j j' : ↥t, dr j < dr j' → σ j < σ j' := by
    intro j j' h
    have h1 : ix j < K := Nat.lt_succ_of_le (hix_le j)
    simp only [hσ]
    calc K * dr j + ix j < K * dr j + K := Nat.add_lt_add_left h1 _
      _ = K * (dr j + 1) := (Nat.mul_succ K (dr j)).symm
      _ ≤ K * dr j' := Nat.mul_le_mul (le_refl K) h
      _ ≤ K * dr j' + ix j' := Nat.le_add_right _ _
  refine ⟨σ, ?_, fun j j' h => hσlt j j' (hdr_mono j j' h), ?_⟩
  · intro j j' hjj'
    rcases lt_trichotomy (dr j) (dr j') with h | h | h
    · exact absurd hjj' (Nat.ne_of_lt (hσlt j j' h))
    · simp only [hσ, h] at hjj'
      exact hix_inj (Nat.add_left_cancel hjj')
    · exact absurd hjj'.symm (Nat.ne_of_lt (hσlt j' j h))
  · intro j hj
    rcases lt_or_eq_of_le (hmax (j : α) j.property) with h | h
    · exact hσlt j X (hdr_mono j X h)
    · have hdreq : dr j = dr X := hdr_eq j X h
      have hixlt : ix j < ix X := by
        rw [hix_X]
        exact hix_lt j ((hXne j).1 hj)
      simp only [hσ, hdreq]
      exact Nat.add_lt_add_left hixlt _

/-! ## Theorem 2.10.1: a ring with the transfinite weak algorithm is a left fir

Cohn 2006 §2.10 p. 172, mirrored:

> "*Any ring with a transfinite right degree function `w` satisfying the transfinite right weak
> algorithm is a right fir, and hence has right pan-ACC. Moreover, every right ideal has a right
> `w`-independent basis.*"

The proof below is the transfinite transcription of `Filtration.free_of_hasWeakAlgorithm` in
`DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean`: a maximal *saturated* left `w`-independent subset of the
ideal, obtained from Zorn's lemma, is a weak `w`-basis.  Two things change from the `ℕ`-valued
case: the minimal-counterexample and the spanning induction run over `WithBot Ordinal` (which is
`WellFoundedLT`) instead of `ℕ`, and the side condition of a dependence is `w (cᵢ * uᵢ) ≤ w a`
rather than `v cᵢ + v uᵢ ≤ v a`, `w` not being additive. -/

namespace TransfiniteDegree

variable (w : TransfiniteDegree R)

theorem bot_lt_deg {x : R} (hx : x ≠ 0) : ⊥ < w.deg x :=
  lt_of_le_of_ne bot_le (Ne.symm (w.deg_ne_bot hx))

theorem deg_sum_le {ι : Type*} (s : Finset ι) (f : ι → R) :
    w.deg (∑ i ∈ s, f i) ≤ s.sup fun i => w.deg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (w.deg_add_le _ _) (max_le_max le_rfl ih)

/-- `a` is left `w`-dependent on the **set** `S`. -/
def LeftDepOnSet (a : R) (S : Set R) : Prop :=
  a = 0 ∨ ∃ (t : Finset R) (c : R → R), ↑t ⊆ S ∧
    w.deg (a - ∑ s ∈ t, c s * s) < w.deg a ∧ ∀ s ∈ t, w.deg (c s * s) ≤ w.deg a

/-- A finite set of (distinct) elements is left `w`-dependent. -/
def FinsetDep (t : Finset R) : Prop := w.LeftDep fun s : ↥t => (s : R)

/-- A set is **left `w`-independent** when no finite subset of it is left `w`-dependent. -/
def SetIndep (S : Set R) : Prop := ∀ t : Finset R, ↑t ⊆ S → ¬ w.FinsetDep t

theorem leftDepOnSet_self {a : R} {S : Set R} (ha : a ∈ S) (ha0 : a ≠ 0) :
    w.LeftDepOnSet a S := by
  classical
  refine Or.inr ⟨{a}, fun _ => 1, by simpa using ha, ?_, ?_⟩
  · simp only [Finset.sum_singleton, one_mul, sub_self, w.deg_zero]
    exact w.bot_lt_deg ha0
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    simp

theorem leftDepOnSet_mono {a : R} {S T : Set R} (hST : S ⊆ T) (h : w.LeftDepOnSet a S) :
    w.LeftDepOnSet a T := by
  rcases h with h | ⟨t, c, hts, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, c, hts.trans hST, h1, h2⟩

/-- Dependence on a `0`-padded subfamily of an *injective* family is dependence on the set of the
retained entries. -/
theorem leftDepOnSet_of_leftDepOn_filter {ι : Type u} [Fintype ι] {a : R} {u : ι → R}
    (hu : Function.Injective u) {p : ι → Prop} [DecidablePred p] {S : Set R}
    (hS : ∀ i, p i → u i ∈ S)
    (h : w.LeftDepOn a fun j => if p j then u j else 0) : w.LeftDepOnSet a S := by
  classical
  rcases h with h | ⟨c, hlt, hdeg⟩
  · exact Or.inl h
  refine Or.inr ⟨{i ∈ (Finset.univ : Finset ι) | p i}.image u, Function.extend u c 0, ?_, ?_, ?_⟩
  · intro s hs
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    exact hS i hi
  · have hsum : ∑ s ∈ {i ∈ (Finset.univ : Finset ι) | p i}.image u, Function.extend u c 0 s * s
        = ∑ i, c i * (if p i then u i else 0) := by
      rw [Finset.sum_image fun x _ y _ hxy => hu hxy, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        by_cases hp : p i <;> simp [hp, hu.extend_apply]
    rw [hsum]
    exact hlt
  · intro s hs
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    rw [hu.extend_apply]
    simpa [hi] using hdeg i

theorem finsetDep_of_coeffs {t : Finset R} (c : R → R)
    (h : w.deg (∑ s ∈ t, c s * s) < t.sup fun s => w.deg (c s * s)) : w.FinsetDep t := by
  refine Or.inr ⟨fun s : ↥t => c (s : R), ?_⟩
  rw [Finset.sum_coe_sort t fun s => c s * s, Finset.univ_eq_attach,
    Finset.sup_attach t fun s => w.deg (c s * s)]
  exact h

theorem not_setIndep_of_leftDepOnSet_diff {B : Set R} {b : R} (hb : b ∈ B) (hb0 : b ≠ 0)
    (h : w.LeftDepOnSet b (B \ {b})) : ¬ w.SetIndep B := by
  classical
  intro hindep
  rcases h with h | ⟨t, c, hts, hlt, hdeg⟩
  · exact hb0 h
  have hbt : b ∉ t := fun hbt => (hts hbt).2 rfl
  have hne : ∀ s ∈ t, s ≠ b := fun s hs hsb => hbt (hsb ▸ hs)
  set c' : R → R := Function.update (fun s => -c s) b 1 with hc'
  have hc'b : c' b = 1 := Function.update_self b 1 _
  have hc'ne : ∀ s, s ≠ b → c' s = -c s := fun s hs => Function.update_of_ne hs 1 _
  refine hindep (insert b t) ?_ (w.finsetDep_of_coeffs c' ?_)
  · intro s hs
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact hb
    · exact (hts hs).1
  · have hsum : (∑ s ∈ insert b t, c' s * s) = b - ∑ s ∈ t, c s * s := by
      rw [Finset.sum_insert hbt, hc'b, one_mul, sub_eq_add_neg]
      congr 1
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun s hs => by rw [hc'ne s (hne s hs), neg_mul]
    have hsup : ((insert b t).sup fun s => w.deg (c' s * s)) = w.deg b := by
      rw [Finset.sup_insert, hc'b, one_mul]
      refine max_eq_left (Finset.sup_le fun s hs => ?_)
      rw [hc'ne s (hne s hs), neg_mul, w.deg_neg]
      exact hdeg s hs
    rw [hsum, hsup]
    exact hlt

theorem zero_notMem_of_setIndep {B : Set R} (h : w.SetIndep B) : (0 : R) ∉ B := by
  intro h0
  exact h {0} (by simpa using h0) (Or.inl ⟨⟨0, by simp⟩, rfl⟩)

theorem not_finsetDep_empty : ¬ w.FinsetDep (∅ : Finset R) := by
  rintro (⟨i, -⟩ | ⟨c, hc⟩)
  · exact (Finset.notMem_empty (i : R)) i.property
  · simp at hc

theorem setIndep_empty : w.SetIndep (∅ : Set R) := by
  intro t ht
  rw [Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 ht)]
  exact w.not_finsetDep_empty

/-- The **saturated** left `w`-independent subsets of a left ideal `I`. -/
def SatIndep (I : Ideal R) : Set (Set R) :=
  {B | B ⊆ (I : Set R) ∧ w.SetIndep B ∧
    ∀ b ∈ B, ∀ x ∈ I, w.deg x < w.deg b → w.LeftDepOnSet x B}

theorem exists_maximal_satIndep (I : Ideal R) : ∃ B, Maximal (· ∈ w.SatIndep I) B := by
  classical
  refine zorn_subset _ fun c hcS hchain => ?_
  rcases c.eq_empty_or_nonempty with rfl | hne
  · exact ⟨∅, ⟨Set.empty_subset _, w.setIndep_empty, by simp⟩, by simp⟩
  · refine ⟨⋃₀ c, ⟨?_, ?_, ?_⟩, fun B hB => Set.subset_sUnion_of_mem hB⟩
    · rintro y ⟨B, hB, hyB⟩
      exact (hcS hB).1 hyB
    · intro t ht hdep
      obtain ⟨B, hB, htB⟩ := exists_mem_of_coe_subset_sUnion hchain hne t ht
      exact (hcS hB).2.1 t htB hdep
    · rintro b ⟨B, hB, hbB⟩ y hyI hlt
      exact w.leftDepOnSet_mono (Set.subset_sUnion_of_mem hB) ((hcS hB).2.2 b hbB y hyI hlt)

/-- **The key step.**  Under the transfinite weak algorithm, a maximal saturated left
`w`-independent subset `B` of a left ideal `I` is a weak `w`-basis. -/
theorem leftDepOnSet_of_maximal_satIndep (hWA : w.HasTransfiniteWeakAlgorithm) {I : Ideal R}
    {B : Set R} (hB : Maximal (· ∈ w.SatIndep I) B) : ∀ x ∈ I, w.LeftDepOnSet x B := by
  classical
  obtain ⟨⟨hBI, hBindep, hBsat⟩, hBmax⟩ := hB
  by_contra hcon
  obtain ⟨x₀, hx₀I, hx₀dep⟩ : ∃ y ∈ I, ¬ w.LeftDepOnSet y B := by
    by_contra hno
    exact hcon fun y hy => by
      by_contra hd
      exact hno ⟨y, hy, hd⟩
  -- Pick a counterexample of least degree.
  set D : Set (WithBot Ordinal.{u}) :=
    {d | ∃ y ∈ I, ¬ w.LeftDepOnSet y B ∧ w.deg y = d} with hD
  have hDne : D.Nonempty := ⟨w.deg x₀, x₀, hx₀I, hx₀dep, rfl⟩
  obtain ⟨d, ⟨x, hxI, hxdep, hxdeg⟩, hdmin⟩ :=
    (wellFounded_lt (α := WithBot Ordinal.{u})).has_min D hDne
  have hmin : ∀ y ∈ I, w.deg y < w.deg x → w.LeftDepOnSet y B := by
    intro y hyI hy
    by_contra hy'
    exact hdmin (w.deg y) ⟨y, hyI, hy', rfl⟩ (by rw [hxdeg] at hy; exact hy)
  have hx0 : x ≠ 0 := fun h => hxdep (Or.inl h)
  have hBdeg : ∀ b ∈ B, w.deg b ≤ w.deg x := fun b hb =>
    le_of_not_gt fun hlt => hxdep (hBsat b hb x hxI hlt)
  have hxB : x ∉ B := fun h => hxdep (w.leftDepOnSet_self h hx0)
  have h0B : (0 : R) ∉ B := w.zero_notMem_of_setIndep hBindep
  have hins : insert x B ∈ w.SatIndep I := by
    refine ⟨Set.insert_subset hxI hBI, ?_, ?_⟩
    · intro t htsub htdep
      by_cases hxt : x ∈ t
      · have htdegs : ∀ s ∈ t, w.deg s ≤ w.deg x := by
          intro s hs
          rcases htsub (Finset.mem_coe.2 hs) with heq | hsB
          · exact le_of_eq (by rw [heq])
          · exact hBdeg s hsB
        have hnotx : ∀ j : ↥t, (j : R) ≠ x → (j : R) ∈ B := by
          intro j hj
          exact (htsub (Finset.mem_coe.2 j.property)).resolve_left hj
        obtain ⟨σ, hσinj, hσref, hσmax⟩ :=
          exists_listing_last_of (fun y : R => w.deg y) hxt htdegs
        obtain ⟨i, hi⟩ := hWA ↥t (fun s : ↥t => (s : R)) htdep σ hσinj
          (fun j j' h => hσref j j' h)
        by_cases hix : (i : R) = x
        · refine hxdep ?_
          have hpred : ∀ j : ↥t, σ j < σ i → (j : R) ∈ B := by
            intro j hj
            refine hnotx j fun hjx => ?_
            have hji : j = i := Subtype.ext (hjx.trans hix.symm)
            rw [hji] at hj
            exact absurd hj (lt_irrefl _)
          have hres : w.LeftDepOnSet (i : R) B :=
            w.leftDepOnSet_of_leftDepOn_filter Subtype.coe_injective hpred hi
          rwa [hix] at hres
        · have hib : (i : R) ∈ B := hnotx i hix
          have hi0 : (i : R) ≠ 0 := fun h => h0B (h ▸ hib)
          have hiX : σ i < σ ⟨x, hxt⟩ := hσmax i hix
          have hpred : ∀ j : ↥t, σ j < σ i → (j : R) ∈ B \ {(i : R)} := by
            intro j hj
            have hjX : j ≠ ⟨x, hxt⟩ := by
              intro hjeq
              rw [hjeq] at hj
              exact absurd (lt_trans hj hiX) (lt_irrefl _)
            refine ⟨hnotx j fun hjx => hjX (Subtype.ext hjx), fun hji => ?_⟩
            have hji' : j = i := Subtype.ext hji
            rw [hji'] at hj
            exact absurd hj (lt_irrefl _)
          have hres : w.LeftDepOnSet (i : R) (B \ {(i : R)}) :=
            w.leftDepOnSet_of_leftDepOn_filter Subtype.coe_injective hpred hi
          exact w.not_setIndep_of_leftDepOnSet_diff hib hi0 hres hBindep
      · refine hBindep t (fun s hs => ?_) htdep
        rcases htsub hs with heq | hsB
        · exact absurd (heq ▸ Finset.mem_coe.1 hs) hxt
        · exact hsB
    · rintro b (rfl | hb) y hyI hylt
      · exact w.leftDepOnSet_mono (Set.subset_insert _ _) (hmin y hyI hylt)
      · exact w.leftDepOnSet_mono (Set.subset_insert _ _)
          (hmin y hyI (lt_of_lt_of_le hylt (hBdeg b hb)))
  exact hxB (hBmax hins (Set.subset_insert x B) (Set.mem_insert x B))

/-- **Theorem 2.10.1** (Cohn 2006 §2.10 p. 172, mirrored to the left): a ring with a
transfinite left degree function satisfying the transfinite left weak algorithm has all its
**left** ideals free. -/
theorem free_of_hasTransfiniteWeakAlgorithm (hWA : w.HasTransfiniteWeakAlgorithm) (I : Ideal R) :
    Module.Free R I := by
  classical
  obtain ⟨B, hBmax⟩ := w.exists_maximal_satIndep I
  obtain ⟨hBI, hBindep, -⟩ := hBmax.1
  have hdep := w.leftDepOnSet_of_maximal_satIndep hWA hBmax
  have h0B : (0 : R) ∉ B := w.zero_notMem_of_setIndep hBindep
  have hspan : ∀ o : WithBot Ordinal.{u}, ∀ y ∈ I, w.deg y ≤ o → y ∈ Submodule.span R B := by
    intro o
    refine wellFounded_lt.induction
      (C := fun o : WithBot Ordinal.{u} => ∀ y ∈ I, w.deg y ≤ o → y ∈ Submodule.span R B) o ?_
    · intro o ih y hyI hdegy
      rcases eq_or_ne y 0 with rfl | hy0
      · exact Submodule.zero_mem _
      obtain h | ⟨t, c, htB, hlt, -⟩ := hdep y hyI
      · exact absurd h hy0
      have hmem : ∑ s ∈ t, c s * s ∈ Submodule.span R B :=
        Submodule.sum_mem _ fun s hs => by
          rw [← smul_eq_mul]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (htB hs))
      have hzI : y - ∑ s ∈ t, c s * s ∈ I :=
        I.sub_mem hyI (Submodule.sum_mem _ fun s hs => I.mul_mem_left _ (hBI (htB hs)))
      have hz : y - ∑ s ∈ t, c s * s ∈ Submodule.span R B :=
        ih _ (lt_of_lt_of_le hlt hdegy) _ hzI le_rfl
      simpa using Submodule.add_mem _ hz hmem
  have hspanI : Submodule.span R B = I :=
    le_antisymm (Submodule.span_le.2 hBI) fun y hy => hspan (w.deg y) y hy le_rfl
  set e : ↥B → I := fun b => ⟨(b : R), hBI b.property⟩ with he
  have hcoe : Function.Injective (fun b : ↥B => (b : R)) := Subtype.coe_injective
  have hli : LinearIndependent R e := by
    rw [linearIndependent_iff']
    intro sfin g hg i hi
    by_contra hgi
    set c : R → R := Function.extend (fun b : ↥B => (b : R)) g 0 with hc
    have hsum : ∑ s ∈ sfin.image (fun b : ↥B => (b : R)), c s * s = 0 := by
      rw [Finset.sum_image fun p _ q _ hpq => hcoe hpq]
      have hterm : ∀ j ∈ sfin, c (j : R) * (j : R) = ((g j • e j : I) : R) := by
        intro j _
        simp [hc, he]
      rw [Finset.sum_congr rfl hterm, ← Submodule.coe_sum, hg]
      rfl
    refine hBindep (sfin.image fun b : ↥B => (b : R)) ?_ (w.finsetDep_of_coeffs c ?_)
    · intro s hs
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hs
      obtain ⟨j, -, rfl⟩ := hs
      exact j.property
    · rw [hsum, w.deg_zero]
      refine lt_of_lt_of_le ?_ (Finset.le_sup (b := (i : R)) (Finset.mem_image_of_mem _ hi))
      have hci : c (i : R) = g i := hcoe.extend_apply g 0 i
      have hne : c (i : R) * (i : R) ≠ 0 := by
        have := w.noZeroDivisors
        refine mul_ne_zero ?_ ?_
        · rw [hci]; exact hgi
        · exact fun h => h0B (h ▸ i.property)
      exact bot_lt_iff_ne_bot.2 (w.deg_ne_bot hne)
  have htop : ⊤ ≤ Submodule.span R (Set.range e) := by
    rw [top_le_iff]
    refine Submodule.map_injective_of_injective I.injective_subtype ?_
    rw [Submodule.map_span, Submodule.map_subtype_top]
    have himg : I.subtype '' (Set.range e) = B := by
      ext y
      constructor
      · rintro ⟨-, ⟨b, rfl⟩, rfl⟩
        exact b.property
      · intro hy
        exact ⟨e ⟨y, hy⟩, ⟨⟨y, hy⟩, rfl⟩, rfl⟩
    rw [himg, hspanI]
  exact Module.Free.of_basis (Module.Basis.mk hli htop)

end TransfiniteDegree

/-! ## The monoids of Theorem 2.10.3 -/

/-- A monoid is **conical** if it has no non-trivial units: `a * b = 1 → a = 1`
(Cohn 2006 §0.1, p. 8). -/
def IsConicalMonoid (S : Type*) [Monoid S] : Prop := ∀ a b : S, a * b = 1 → a = 1

/-- A monoid is **rigid** (*equidivisible*) if it is cancellative and
`aS ∩ bS ≠ ∅ → aS ⊆ bS ∨ bS ⊆ aS` (Cohn 2006 §0.7, p. 32, displayed formula (8)); i.e. the
left factors of every element form a chain.  Cohn shows the condition is left–right symmetric. -/
structure IsRigidMonoid (S : Type*) [Monoid S] : Prop where
  /-- Rigidity includes cancellation. -/
  isCancelMul : IsCancelMul S
  /-- Cohn (8): overlapping principal right ideals are comparable. -/
  chain : ∀ a b : S, (∃ s t : S, a * s = b * t) → (∃ u : S, a = b * u) ∨ (∃ u : S, b = a * u)

/-- A monoid satisfies **right `ACC₁`** if its principal right ideals satisfy the ascending chain
condition — equivalently, the relation "`v` is a *proper* left divisor of `u`" is well-founded.
(An infinite descending chain for this relation is exactly an infinite strictly ascending chain
`u₁S ⊊ u₂S ⊊ ⋯`.) -/
def MonoidRightACC1 (S : Type*) [Monoid S] : Prop :=
  WellFounded fun v u : S => (∃ s : S, u = v * s) ∧ ¬ ∃ t : S, v = u * t

/-! ## Step 1: the transfinite degree of a conical rigid monoid with right `ACC₁`

Cohn 2006 §2.10 pp. 172–173.  Left divisibility (3) is a partial order with DCC whose
lower segments are chains, hence well-ordered; `Cohn.mdeg s` is the order type of the *strict*
lower segment of `s`.  (Cohn writes "the lower segment determined by `s`, i.e. `{x ∈ S | x ≤ s}`";
the segment must be read strictly, since `T.1` asks for `w 1 = 0` while `{x | x ≤ 1} = {1}` has
order type `1`.  With the strict reading everything below goes through, and `mdeg` becomes
*additive*: `mdeg (c * u) = mdeg c + mdeg u`, which is Cohn's (4) and (5) in a sharper form.) -/

/-- The three hypotheses of Cohn's Theorem 2.10.3, bundled so that the well-order on each lower
segment can be an instance. -/
class IsCohnMonoid (S : Type u) [Monoid S] : Prop where
  /-- No non-trivial units. -/
  conical : IsConicalMonoid S
  /-- Cancellative, with comparable overlapping principal right ideals. -/
  rigid : IsRigidMonoid S
  /-- ACC on principal right ideals. -/
  rightACC1 : MonoidRightACC1 S

namespace Cohn

variable {S : Type u} [Monoid S]

/-! ### Arithmetic of `WithBot Ordinal`

Cohn's degree takes values in `WithBot Ordinal` (`⊥` is his `w 0 = −1`).  Ordinal addition is
monotone in both arguments, but it is **not** cancellative on either side weakly
(`1 + ω = 0 + ω = ω`) — this is the whole source of difficulty in §2.10, and the reason `T.3` is
stated instead of additivity.  It *is* strictly right-cancellative,
`β + γ < δ + γ → β < δ` (`lt_of_wb_add_lt_add_right`), and that one-sided strict cancellation is
the only cancellation used anywhere below. -/

theorem wb_add_le_add_right {a b : WithBot Ordinal.{u}} (h : a ≤ b) (c : WithBot Ordinal.{u}) :
    a + c ≤ b + c := by
  cases c with
  | bot => simp
  | coe c => cases a with
    | bot => simp
    | coe a => cases b with
      | bot => simp at h
      | coe b =>
        rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
        exact add_le_add_left (by exact_mod_cast h) c

theorem wb_add_le_add_left {b c : WithBot Ordinal.{u}} (h : b ≤ c) (a : WithBot Ordinal.{u}) :
    a + b ≤ a + c := by
  cases a with
  | bot => simp
  | coe a => cases b with
    | bot => simp
    | coe b => cases c with
      | bot => simp at h
      | coe c =>
        rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_le_coe]
        exact add_le_add_right (by exact_mod_cast h) a

/-- **Strict right cancellation** in `WithBot Ordinal`: `β + γ < δ + γ → β < δ`.  (The weak form
`β + γ ≤ δ + γ → β ≤ δ` is *false*: `1 + ω = 0 + ω`.  Contrast
`DartLean.FA.le_of_add_le_add_right'` in `DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean`, which is the weak
form in `WithBot ℕ` and is exactly what the `ℕ`-valued weak algorithm uses where the ordinal
argument has to induct instead.) -/
theorem lt_of_wb_add_lt_add_right {b c d : WithBot Ordinal.{u}} (h : b + c < d + c) : b < d := by
  cases c with
  | bot => simp at h
  | coe c => cases d with
    | bot => rw [WithBot.bot_add] at h; simp at h
    | coe d => cases b with
      | bot => exact bot_lt_iff_ne_bot.2 (by simp)
      | coe b =>
        rw [← WithBot.coe_add, ← WithBot.coe_add, WithBot.coe_lt_coe] at h
        rw [WithBot.coe_lt_coe]
        by_contra hcon
        exact absurd (add_le_add_left (not_lt.1 hcon) c) (not_le.2 h)

instance (priority := 100) IsCohnMonoid.toIsCancelMul [IsCohnMonoid S] : IsCancelMul S :=
  IsCohnMonoid.rigid.isCancelMul

/-- Cohn's preordering (3) of Cohn 2006 p. 172: `LeftDvd a b` says `b = a s`. -/
def LeftDvd (a b : S) : Prop := ∃ c : S, b = a * c

/-- The strict form of `LeftDvd`; `MonoidRightACC1 S` is by definition its well-foundedness. -/
def LeftLt (a b : S) : Prop := LeftDvd a b ∧ ¬ LeftDvd b a

theorem monoidRightACC1_iff_wellFounded_leftLt :
    MonoidRightACC1 S ↔ WellFounded (LeftLt : S → S → Prop) := Iff.rfl

@[refl] theorem LeftDvd.rfl' (a : S) : LeftDvd a a := ⟨1, (mul_one a).symm⟩

theorem LeftDvd.trans {a b c : S} (h₁ : LeftDvd a b) (h₂ : LeftDvd b c) : LeftDvd a c := by
  obtain ⟨x, rfl⟩ := h₁
  obtain ⟨y, rfl⟩ := h₂
  exact ⟨x * y, mul_assoc a x y⟩

theorem LeftDvd.one_left (a : S) : LeftDvd 1 a := ⟨a, (one_mul a).symm⟩

theorem LeftDvd.mul_right (a c : S) : LeftDvd a (a * c) := ⟨c, rfl⟩

theorem LeftDvd.mul_left {a b : S} (c : S) (h : LeftDvd a b) : LeftDvd (c * a) (c * b) := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨x, (mul_assoc c a x).symm⟩

theorem LeftDvd.of_mul_left [IsCohnMonoid S] {a b c : S} (h : LeftDvd (c * a) (c * b)) :
    LeftDvd a b := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, mul_left_cancel (by rw [hx, mul_assoc])⟩

theorem leftDvd_mul_left_iff [IsCohnMonoid S] {a b c : S} :
    LeftDvd (c * a) (c * b) ↔ LeftDvd a b :=
  ⟨LeftDvd.of_mul_left, LeftDvd.mul_left c⟩

theorem LeftDvd.antisymm [IsCohnMonoid S] {a b : S} (h₁ : LeftDvd a b) (h₂ : LeftDvd b a) :
    a = b := by
  obtain ⟨s, rfl⟩ := h₁
  obtain ⟨t, ht⟩ := h₂
  have h : a * (s * t) = a * 1 := by rw [← mul_assoc, ← ht, mul_one]
  rw [IsCohnMonoid.conical s t (mul_left_cancel h), mul_one]

theorem LeftLt.trans {a b c : S} (h₁ : LeftLt a b) (h₂ : LeftLt b c) : LeftLt a c :=
  ⟨h₁.1.trans h₂.1, fun h => h₂.2 (h.trans h₁.1)⟩

theorem LeftLt.irrefl (a : S) : ¬ LeftLt a a := fun h => h.2 h.1

theorem LeftLt.ne [IsCohnMonoid S] {a b : S} (h : LeftLt a b) : a ≠ b := by
  rintro rfl; exact h.2 h.1

/-- Rigidity: two left divisors of a common element are comparable. -/
theorem leftDvd_total [IsCohnMonoid S] {x y s : S} (hx : LeftDvd x s) (hy : LeftDvd y s) :
    LeftDvd x y ∨ LeftDvd y x := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  rcases IsCohnMonoid.rigid.chain x y ⟨a, b, by rw [← ha, ← hb]⟩ with ⟨u, hu⟩ | ⟨u, hu⟩
  · exact Or.inr ⟨u, hu⟩
  · exact Or.inl ⟨u, hu⟩

theorem leftLt_trichotomous [IsCohnMonoid S] {x y s : S} (hx : LeftDvd x s) (hy : LeftDvd y s) :
    LeftLt x y ∨ x = y ∨ LeftLt y x := by
  rcases leftDvd_total hx hy with h | h
  · by_cases h' : LeftDvd y x
    · exact Or.inr (Or.inl (h.antisymm h'))
    · exact Or.inl ⟨h, h'⟩
  · by_cases h' : LeftDvd x y
    · exact Or.inr (Or.inl (h'.antisymm h))
    · exact Or.inr (Or.inr ⟨h, h'⟩)

theorem leftLt_one_iff [IsCohnMonoid S] {s : S} : LeftLt 1 s ↔ s ≠ 1 := by
  refine ⟨fun h hs => h.2 (by rw [hs]), fun hs => ⟨LeftDvd.one_left s, fun ⟨c, hc⟩ => ?_⟩⟩
  exact hs (IsCohnMonoid.conical s c hc.symm)

/-! ### The well-order on a lower segment -/

/-- Cohn's strict lower segment of `s`, ordered by left divisibility. -/
def lowerRel (s : S) : {x : S // LeftLt x s} → {x : S // LeftLt x s} → Prop :=
  fun a b => LeftLt a.val b.val

instance instIsWellOrderLowerRel [IsCohnMonoid S] (s : S) :
    IsWellOrder {x : S // LeftLt x s} (lowerRel s) where
  wf := InvImage.wf (fun a : {x : S // LeftLt x s} => a.val) IsCohnMonoid.rightACC1
  trichotomous := by
    intro a b hab hba
    rcases leftLt_trichotomous a.property.1 b.property.1 with h | h | h
    · exact absurd h hab
    · exact Subtype.ext h
    · exact absurd h hba

/-- **Cohn's transfinite degree** on a conical rigid monoid with right `ACC₁`
(Cohn 2006 p. 173): the order type of the strict lower segment of `s` for left
divisibility. -/
noncomputable def mdeg [IsCohnMonoid S] (s : S) : Ordinal.{u} := Ordinal.type (lowerRel s)

variable [IsCohnMonoid S]

@[simp] theorem mdeg_one : mdeg (1 : S) = 0 := by
  have : IsEmpty {x : S // LeftLt x (1 : S)} := ⟨fun x => x.property.2 (LeftDvd.one_left x.val)⟩
  exact Ordinal.type_of_isEmpty _

/-- A strictly smaller left divisor has strictly smaller degree: its lower segment is the
principal initial segment of the bigger one determined by it. -/
theorem mdeg_lt_mdeg {a b : S} (hab : LeftLt a b) : mdeg a < mdeg b := by
  have f : @PrincipalSeg _ _ (lowerRel a) (lowerRel b) :=
    { toRelEmbedding :=
        ⟨⟨fun x => ⟨x.val, x.property.trans hab⟩, fun x y h => by
            have h' := congrArg Subtype.val h
            exact Subtype.ext h'⟩, Iff.rfl⟩
      top := ⟨a, hab⟩
      mem_range_iff_rel' := fun y => by
        constructor
        · rintro ⟨x, rfl⟩
          exact x.property
        · intro h
          exact ⟨⟨y.val, h⟩, rfl⟩ }
  exact f.ordinal_type_lt

theorem mdeg_le_mdeg {a b : S} (hab : LeftDvd a b) : mdeg a ≤ mdeg b := by
  by_cases h : LeftDvd b a
  · exact le_of_eq (congrArg mdeg (hab.antisymm h))
  · exact le_of_lt (mdeg_lt_mdeg ⟨hab, h⟩)

theorem mdeg_pos {s : S} (hs : s ≠ 1) : 0 < mdeg s := by
  rw [← mdeg_one (S := S)]
  exact mdeg_lt_mdeg (leftLt_one_iff.2 hs)

theorem eq_one_of_mdeg_eq_zero {s : S} (h : mdeg s = 0) : s = 1 := by
  by_contra hs
  exact absurd h (ne_of_gt (mdeg_pos hs))

/-! ### Additivity -/

/-- The strict lower segment of `c * u` is the lower segment of `c` followed by a copy of that of
`u`, translated by `c`.  This is the sharp form of Cohn's (4) and (5) (Cohn 2006 p. 173). -/
theorem mdeg_mul (c u : S) : mdeg (c * u) = mdeg c + mdeg u := by
  have hcu : LeftDvd c (c * u) := LeftDvd.mul_right c u
  -- the embedding of the two pieces into the lower segment of `c * u`
  have hinl : ∀ x : {x : S // LeftLt x c}, LeftLt x.val (c * u) := by
    rintro ⟨x, hx⟩
    refine ⟨hx.1.trans hcu, fun h => hx.2 (hcu.trans h)⟩
  have hinr : ∀ y : {y : S // LeftLt y u}, LeftLt (c * y.val) (c * u) := by
    rintro ⟨y, hy⟩
    exact ⟨LeftDvd.mul_left c hy.1, fun h => hy.2 (LeftDvd.of_mul_left h)⟩
  set g : ({x : S // LeftLt x c} ⊕ {y : S // LeftLt y u}) → {x : S // LeftLt x (c * u)} :=
    fun z => Sum.rec (fun x => ⟨x.val, hinl x⟩) (fun y => ⟨c * y.val, hinr y⟩) z with hg
  -- an element of the left piece is strictly below every element of the right piece
  have hcross : ∀ (x : {x : S // LeftLt x c}) (y : {y : S // LeftLt y u}),
      LeftLt x.val (c * y.val) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨hx.1.trans (LeftDvd.mul_right c y), fun h => hx.2 ?_⟩
    exact (LeftDvd.mul_right c y).trans h
  have hmap : ∀ z z' : ({x : S // LeftLt x c} ⊕ {y : S // LeftLt y u}),
      lowerRel (c * u) (g z) (g z') ↔ Sum.Lex (lowerRel c) (lowerRel u) z z' := by
    rintro (x | y) (x' | y')
    · exact ⟨fun h => Sum.Lex.inl h, fun h => by cases h with | inl h => exact h⟩
    · exact ⟨fun _ => Sum.Lex.sep _ _, fun _ => hcross x y'⟩
    · refine ⟨fun h => absurd ((hcross x' y).trans h) (LeftLt.irrefl _), fun h => ?_⟩
      cases h
    · refine ⟨fun h => Sum.Lex.inr ⟨LeftDvd.of_mul_left h.1, fun h' => h.2 ?_⟩, fun h => ?_⟩
      · exact LeftDvd.mul_left c h'
      · cases h with
        | inr h => exact ⟨LeftDvd.mul_left c h.1, fun h' => h.2 (LeftDvd.of_mul_left h')⟩
  have hinj : Function.Injective g := by
    rintro (x | y) (x' | y') h
    · have h' := congrArg Subtype.val h
      exact congrArg Sum.inl (Subtype.ext h')
    · exact absurd (show x.val = c * y'.val from congrArg Subtype.val h) (by
        intro he; exact (hcross x y').2 (he ▸ LeftDvd.rfl' _))
    · exact absurd (show c * y.val = x'.val from congrArg Subtype.val h) (by
        intro he; exact (hcross x' y).2 (he ▸ LeftDvd.rfl' _))
    · refine congrArg Sum.inr (Subtype.ext (mul_left_cancel (a := c) ?_))
      exact congrArg Subtype.val h
  have hsurj : Function.Surjective g := by
    rintro ⟨x, hx⟩
    rcases leftLt_trichotomous hx.1 hcu with h | h | h
    · exact ⟨Sum.inl ⟨x, h⟩, rfl⟩
    · refine ⟨Sum.inr ⟨1, leftLt_one_iff.2 ?_⟩, Subtype.ext (by simp [hg, h])⟩
      rintro rfl
      exact hx.2 (by rw [mul_one, h])
    · obtain ⟨y, rfl⟩ := h.1
      refine ⟨Sum.inr ⟨y, ⟨LeftDvd.of_mul_left hx.1, fun hy => hx.2 ?_⟩⟩, rfl⟩
      exact LeftDvd.mul_left c hy
  have hiso : Sum.Lex (lowerRel c) (lowerRel u) ≃r lowerRel (c * u) :=
    RelIso.ofSurjective ⟨⟨g, hinj⟩, fun {z z'} => hmap z z'⟩ hsurj
  have hty : Ordinal.type (lowerRel (c * u))
      = Ordinal.type (lowerRel c) + Ordinal.type (lowerRel u) := by
    rw [← Ordinal.type_sum_lex (lowerRel c) (lowerRel u)]
    exact hiso.ordinalType_congr.symm
  exact hty

/-! ## Step 2: the transfinite degree of the monoid algebra

Cohn 2006 p. 173: `w (∑ λ_s s) = max {w s | λ_s ≠ 0}`.  `T.1` and `T.2` are formal;
`T.3` is Cohn's leading-term argument, which here takes the form of a `UniqueMul`: if `u` is a
leading term of `a` and `v ∈ supp b` is maximal for *right* divisibility, then `u * v` is
reachable in exactly one way as a product of support elements, so it survives in `a * b`. -/

section MonoidAlgebraDegree

open MonoidAlgebra

variable {k : Type u} [Field k] {S : Type u} [Monoid S] [IsCohnMonoid S]

omit [IsCohnMonoid S] in
theorem coeff_ne_zero_iff {a : MonoidAlgebra k S} : a.coeff ≠ 0 ↔ a ≠ 0 := by
  refine not_congr ⟨fun h => coeff_injective (by rw [h]; rfl), fun h => by rw [h]; rfl⟩

/-- Cohn's extension of `Cohn.mdeg` to the monoid algebra (Cohn 2006 p. 173). -/
noncomputable def adeg (a : MonoidAlgebra k S) : WithBot Ordinal.{u} :=
  a.coeff.support.sup fun s => ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})

theorem mdeg_le_adeg {a : MonoidAlgebra k S} {s : S} (hs : s ∈ a.coeff.support) :
    ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg a :=
  Finset.le_sup (f := fun s : S => ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})) hs

theorem adeg_le_iff {a : MonoidAlgebra k S} {d : WithBot Ordinal.{u}} :
    adeg a ≤ d ↔ ∀ s ∈ a.coeff.support, ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ d :=
  Finset.sup_le_iff

@[simp] theorem adeg_eq_bot_iff {a : MonoidAlgebra k S} : adeg a = ⊥ ↔ a = 0 := by
  rw [adeg, Finset.sup_eq_bot_iff]
  refine ⟨fun h => ?_, ?_⟩
  · have hs : a.coeff.support = ∅ :=
      Finset.eq_empty_of_forall_notMem fun s hs => by simpa using h s hs
    exact coeff_injective (by rw [Finsupp.support_eq_empty.1 hs]; rfl)
  · rintro rfl s hs
    simp only [coeff_zero, Finsupp.support_zero, Finset.notMem_empty] at hs

theorem adeg_zero : adeg (0 : MonoidAlgebra k S) = ⊥ := adeg_eq_bot_iff.2 rfl

theorem exists_mem_support_adeg {a : MonoidAlgebra k S} (ha : a ≠ 0) :
    ∃ s ∈ a.coeff.support, ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u}) = adeg a := by
  obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup a.coeff.support
    (Finsupp.support_nonempty_iff.2 (coeff_ne_zero_iff.2 ha))
    (fun s => ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u}))
  exact ⟨s, hs, hsup.symm⟩

@[simp] theorem adeg_one : adeg (1 : MonoidAlgebra k S) = ((0 : Ordinal.{u}) : WithBot _) := by
  have h : (1 : MonoidAlgebra k S).coeff.support = {1} := by
    rw [show (1 : MonoidAlgebra k S) = single 1 1 from rfl, coeff_single]
    simp
  rw [adeg, h, Finset.sup_singleton, mdeg_one]

theorem adeg_sub_le (x y : MonoidAlgebra k S) : adeg (x - y) ≤ max (adeg x) (adeg y) := by
  classical
  rw [adeg]
  refine Finset.sup_le fun s hs => ?_
  have hsub : (x - y).coeff = x.coeff - y.coeff := rfl
  rw [hsub] at hs
  rcases Finset.mem_union.1 (Finsupp.support_sub hs) with h | h
  · exact le_trans (mdeg_le_adeg h) (le_max_left _ _)
  · exact le_trans (mdeg_le_adeg h) (le_max_right _ _)

/-- A nonempty finite subset of `S` contains an element that is not a **proper left multiple** of
any of its members; Cohn's "choose `j` so that `v_j` is not a right factor of any `v_k`"
(Cohn 2006 p. 173).  Proper left divisibility is a strict partial order (cancellation gives
irreflexivity, conicality transitivity), and a strict partial order on a finite set has maximal
elements — note that it is *not* well-founded on `S` itself. -/
theorem exists_rightDvd_maximal {t : Finset S} (ht : t.Nonempty) :
    ∃ v ∈ t, ∀ u ∈ t, ∀ s : S, u = s * v → s = 1 := by
  classical
  set ρ : ↥t → ↥t → Prop := fun a b => (∃ s : S, (b : S) = s * (a : S)) ∧ (a : S) ≠ (b : S) with hρ
  have htrans : ∀ a b c : ↥t, ρ a b → ρ b c → ρ a c := by
    rintro a b c ⟨⟨s, hs⟩, hab⟩ ⟨⟨s', hs'⟩, hbc⟩
    refine ⟨⟨s' * s, by rw [hs', hs, mul_assoc]⟩, fun hac => ?_⟩
    have hfix : (s' * s) * (a : S) = 1 * (a : S) := by
      rw [one_mul, mul_assoc, ← hs, ← hs', ← hac]
    have h1 : s' * s = 1 := mul_right_cancel hfix
    have hs1 : s = 1 := by
      have hs' := IsCohnMonoid.conical s' s h1
      rw [hs', one_mul] at h1
      exact h1
    exact hab (by rw [hs, hs1, one_mul])
  have : IsTrans ↥t (fun a b => ρ b a) := ⟨fun a b c h₁ h₂ => htrans c b a h₂ h₁⟩
  have : Std.Irrefl (fun a b : ↥t => ρ b a) := ⟨fun a h => h.2 rfl⟩
  obtain ⟨v, -, hvmin⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl (fun a b : ↥t => ρ b a)).has_min Set.univ
      ⟨⟨ht.choose, ht.choose_spec⟩, trivial⟩
  refine ⟨v, v.property, fun u hu s hus => ?_⟩
  have hnot : ¬ ρ v ⟨u, hu⟩ := hvmin ⟨u, hu⟩ trivial
  have huv : (v : S) = u := by
    by_contra hne
    exact hnot ⟨⟨s, hus⟩, hne⟩
  have hcan : s * (v : S) = 1 * (v : S) := by rw [one_mul, ← hus, huv]
  exact mul_right_cancel hcan

/-- **`T.3` for the monoid algebra** in Cohn's own (right-handed) orientation:
`w (a b) ≥ w a` for `b ≠ 0` (Cohn 2006 p. 173).  A leading term `u` of `a` times a
right-divisibility-maximal term `v` of `b` cannot be cancelled. -/
theorem adeg_le_adeg_mul (a b : MonoidAlgebra k S) (hb : b ≠ 0) : adeg a ≤ adeg (a * b) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [adeg_zero]
  obtain ⟨u, hu, hud⟩ := exists_mem_support_adeg ha
  obtain ⟨v, hv, hvmax⟩ :=
    exists_rightDvd_maximal (Finsupp.support_nonempty_iff.2 (coeff_ne_zero_iff.2 hb))
  have huniq : UniqueMul a.coeff.support b.coeff.support u v := by
    intro p q hp hq hpq
    have hpdvd : LeftDvd p (u * v) := ⟨q, hpq.symm⟩
    have hudvd : LeftDvd u (u * v) := LeftDvd.mul_right u v
    rcases leftDvd_total hudvd hpdvd with h | h
    · have hpu : p = u := by
        refine LeftDvd.antisymm ?_ h
        by_contra hnd
        have hlt : mdeg u < mdeg p := mdeg_lt_mdeg ⟨h, hnd⟩
        have h1 : ((mdeg p : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg a := mdeg_le_adeg hp
        rw [← hud] at h1
        exact absurd (by exact_mod_cast h1 : mdeg p ≤ mdeg u) (not_le.2 hlt)
      subst hpu
      exact ⟨rfl, mul_left_cancel hpq⟩
    · obtain ⟨t, ht⟩ := h
      have hq' : q = t * v := mul_left_cancel (a := p) (by rw [hpq, ht, mul_assoc])
      have ht1 : t = 1 := hvmax q hq t hq'
      rw [ht1, one_mul] at hq'
      exact ⟨by rw [ht, ht1, mul_one], hq'⟩
  have hcoeff : (a * b).coeff (u * v) = a.coeff u * b.coeff v := coeff_mul_mul_of_uniqueMul huniq
  have hmem : u * v ∈ (a * b).coeff.support := by
    refine Finsupp.mem_support_iff.2 ?_
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hu) (Finsupp.mem_support_iff.1 hv)
  calc adeg a = ((mdeg u : Ordinal.{u}) : WithBot Ordinal.{u}) := hud.symm
    _ ≤ ((mdeg (u * v) : Ordinal.{u}) : WithBot Ordinal.{u}) := by
        exact_mod_cast mdeg_le_mdeg (LeftDvd.mul_right u v)
    _ ≤ adeg (a * b) := mdeg_le_adeg hmem

/-! ### Additivity of `adeg`

Cohn never states this, and it is the key to everything that needs more than `T.3`:

`adeg (a * b) = adeg a + adeg b`.

`≤` is sub-additivity (`adeg_mul_le`), from `MonoidAlgebra.support_coeff_mul_subset` and
`mdeg_mul`.  `≥` is the *same* `UniqueMul` argument as `adeg_le_adeg_mul`, but with the second
factor `v` chosen right-divisibility-maximal **inside** `{v ∈ supp b | mdeg v = adeg b}`
(`exists_rightDvd_maximal_adeg`) rather than merely of maximal degree, so that `mdeg v = adeg b`
holds as well.  That refinement is legitimate because the set of maximal-degree support elements
is closed under those of its left multiples that lie in `supp b`: `mdeg (s * v) = mdeg s + mdeg v`
is `≥ mdeg v`, so a left multiple of a maximal-degree element that is still in the support is
itself of maximal degree. -/

theorem adeg_neg (x : MonoidAlgebra k S) : adeg (-x) = adeg x := by
  refine le_antisymm ?_ ?_
  · have h := adeg_sub_le (0 : MonoidAlgebra k S) x
    rwa [zero_sub, adeg_zero, max_eq_right bot_le] at h
  · have h := adeg_sub_le (0 : MonoidAlgebra k S) (-x)
    rwa [zero_sub, neg_neg, adeg_zero, max_eq_right bot_le] at h

theorem adeg_add_le (x y : MonoidAlgebra k S) : adeg (x + y) ≤ max (adeg x) (adeg y) := by
  have h := adeg_sub_le x (-y)
  rwa [sub_neg_eq_add, adeg_neg] at h

theorem adeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → MonoidAlgebra k S) :
    adeg (∑ i ∈ s, f i) ≤ s.sup fun i => adeg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [adeg_zero]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (adeg_add_le _ _) (max_le_max le_rfl ih)

theorem adeg_smul_le (r : k) (a : MonoidAlgebra k S) : adeg (r • a) ≤ adeg a := by
  rw [adeg_le_iff]
  intro s hs
  refine mdeg_le_adeg ?_
  rw [Finsupp.mem_support_iff] at hs ⊢
  intro h
  rw [coeff_smul_apply] at hs
  exact hs (by rw [h, smul_zero])

/-- **Sub-additivity of `adeg`**: `w (a * b) ≤ w a + w b`.  Every support element of `a * b` is a
product of support elements of `a` and of `b`, and `mdeg` is additive. -/
theorem adeg_mul_le (a b : MonoidAlgebra k S) : adeg (a * b) ≤ adeg a + adeg b := by
  classical
  rw [adeg_le_iff]
  intro s hs
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.mem_mul.1 (support_coeff_mul_subset a b hs)
  calc ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})
      = ((mdeg p : Ordinal.{u}) : WithBot Ordinal.{u})
          + ((mdeg q : Ordinal.{u}) : WithBot Ordinal.{u}) := by
        rw [← hpq, ← WithBot.coe_add, mdeg_mul]
    _ ≤ adeg a + ((mdeg q : Ordinal.{u}) : WithBot Ordinal.{u}) :=
        wb_add_le_add_right (mdeg_le_adeg hp) _
    _ ≤ adeg a + adeg b := wb_add_le_add_left (mdeg_le_adeg hq) _

/-- The **refined maximal choice** of Cohn's second factor: a support element of `b` that has
maximal `mdeg` *and* is not a proper left multiple of any support element of `b`.  This is
`exists_rightDvd_maximal` applied to the (nonempty) subset of support elements of maximal degree;
the maximality transfers back to the whole support because a support element that is a left
multiple of a maximal-degree element is itself of maximal degree. -/
theorem exists_rightDvd_maximal_adeg {b : MonoidAlgebra k S} (hb : b ≠ 0) :
    ∃ v ∈ b.coeff.support, ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) = adeg b ∧
      ∀ u ∈ b.coeff.support, ∀ s : S, u = s * v → s = 1 := by
  classical
  set t : Finset S :=
    {v ∈ b.coeff.support | ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) = adeg b} with ht
  have htne : t.Nonempty := by
    obtain ⟨s, hs, hsd⟩ := exists_mem_support_adeg hb
    exact ⟨s, by simp [ht, hs, hsd]⟩
  obtain ⟨v, hvt, hvmax⟩ := exists_rightDvd_maximal htne
  have hv : v ∈ b.coeff.support ∧ ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) = adeg b := by
    simpa [ht] using hvt
  refine ⟨v, hv.1, hv.2, fun u hu s hus => ?_⟩
  refine hvmax u ?_ s hus
  have h1 : ((mdeg u : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg b := mdeg_le_adeg hu
  have h2 : mdeg v ≤ mdeg u := by
    rw [hus, mdeg_mul]
    exact le_add_self
  have h3 : ((mdeg u : Ordinal.{u}) : WithBot Ordinal.{u}) = adeg b := by
    refine le_antisymm h1 ?_
    rw [← hv.2]
    exact_mod_cast h2
  simp [ht, hu, h3]

/-- **Super-additivity of `adeg`**: `w a + w b ≤ w (a * b)`.  If `u` is a leading term of `a` and
`v` is the refined maximal choice in `supp b`, then `u * v` is reachable in exactly one way as a
product of support elements, so it survives in `a * b` and has degree `mdeg u + mdeg v`. -/
theorem adeg_add_le_adeg_mul (a b : MonoidAlgebra k S) :
    adeg a + adeg b ≤ adeg (a * b) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp [adeg_zero]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [adeg_zero]
  obtain ⟨u, hu, hud⟩ := exists_mem_support_adeg ha
  obtain ⟨v, hv, hvd, hvmax⟩ := exists_rightDvd_maximal_adeg hb
  have huniq : UniqueMul a.coeff.support b.coeff.support u v := by
    intro p q hp hq hpq
    have hpdvd : LeftDvd p (u * v) := ⟨q, hpq.symm⟩
    have hudvd : LeftDvd u (u * v) := LeftDvd.mul_right u v
    rcases leftDvd_total hudvd hpdvd with h | h
    · have hpu : p = u := by
        refine LeftDvd.antisymm ?_ h
        by_contra hnd
        have hlt : mdeg u < mdeg p := mdeg_lt_mdeg ⟨h, hnd⟩
        have h1 : ((mdeg p : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg a := mdeg_le_adeg hp
        rw [← hud] at h1
        exact absurd (by exact_mod_cast h1 : mdeg p ≤ mdeg u) (not_le.2 hlt)
      subst hpu
      exact ⟨rfl, mul_left_cancel hpq⟩
    · obtain ⟨t, ht⟩ := h
      have hq' : q = t * v := mul_left_cancel (a := p) (by rw [hpq, ht, mul_assoc])
      have ht1 : t = 1 := hvmax q hq t hq'
      rw [ht1, one_mul] at hq'
      exact ⟨by rw [ht, ht1, mul_one], hq'⟩
  have hcoeff : (a * b).coeff (u * v) = a.coeff u * b.coeff v := coeff_mul_mul_of_uniqueMul huniq
  have hmem : u * v ∈ (a * b).coeff.support := by
    refine Finsupp.mem_support_iff.2 ?_
    rw [hcoeff]
    exact mul_ne_zero (Finsupp.mem_support_iff.1 hu) (Finsupp.mem_support_iff.1 hv)
  calc adeg a + adeg b = ((mdeg u + mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) := by
        rw [← hud, ← hvd]; rfl
    _ = ((mdeg (u * v) : Ordinal.{u}) : WithBot Ordinal.{u}) := by rw [mdeg_mul]
    _ ≤ adeg (a * b) := mdeg_le_adeg hmem

/-- **`adeg` is additive.**  The lemma Cohn never states; `T.3` (`adeg_le_adeg_mul`) is the
immediate consequence `adeg a ≤ adeg a + adeg b`.  Contrast his `T.3`-only axiomatization, which
was chosen because additivity fails for the *ordinary* transfinite value functions he has in
mind — it holds here because `mdeg` on the monoid is additive on the nose (`mdeg_mul`). -/
theorem adeg_mul (a b : MonoidAlgebra k S) : adeg (a * b) = adeg a + adeg b :=
  le_antisymm (adeg_mul_le a b) (adeg_add_le_adeg_mul a b)

/-- An element of degree `0` is a non-zero scalar multiple of `1`, hence a unit. -/
theorem isUnit_of_adeg_eq_zero {a : MonoidAlgebra k S}
    (h : adeg a = ((0 : Ordinal.{u}) : WithBot Ordinal.{u})) : IsUnit a := by
  classical
  have ha : a ≠ 0 := by
    intro h0; rw [h0, adeg_zero] at h; exact absurd h (by simp)
  have hsupp : a.coeff.support ⊆ {1} := by
    intro s hs
    have h1 : ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})
        ≤ ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) := h ▸ mdeg_le_adeg hs
    have h2 : mdeg s ≤ 0 := by exact_mod_cast h1
    simpa using eq_one_of_mdeg_eq_zero (le_antisymm h2 (bot_le : (0 : Ordinal) ≤ mdeg s))
  set c : k := a.coeff 1 with hc
  have hc0 : c ≠ 0 := by
    intro h0
    refine ha (coeff_injective (Finsupp.ext fun s => ?_))
    rcases eq_or_ne s 1 with rfl | hs
    · simpa using h0
    · have hns : s ∉ a.coeff.support := fun hm => hs (by simpa using hsupp hm)
      simpa using Finsupp.notMem_support_iff.1 hns
  have haeq : a = single (1 : S) c := by
    refine coeff_injective (Finsupp.ext fun s => ?_)
    rcases eq_or_ne s 1 with rfl | hs
    · simp [coeff_single, hc]
    · have hns : s ∉ a.coeff.support := fun hm => hs (by simpa using hsupp hm)
      rw [Finsupp.notMem_support_iff.1 hns]
      simp [coeff_single, Ne.symm hs]
  rw [haeq]
  refine ⟨⟨single (1 : S) c, single (1 : S) c⁻¹, ?_, ?_⟩, rfl⟩
  · rw [single_mul_single, one_mul, mul_inv_cancel₀ hc0]; rfl
  · rw [single_mul_single, one_mul, inv_mul_cancel₀ hc0]; rfl

/-- **ACC on principal right ideals of `kS`**, straight from additivity of `adeg` — and with no
appeal at all to Cohn's Theorem 2.10.3.

If `a (kS) ⊊ b (kS)` then `a = b c` with `c` a non-unit, so `adeg c > 0` by
`isUnit_of_adeg_eq_zero`, and `adeg a = adeg b + adeg c > adeg b` because ordinal addition **is**
strictly monotone in its *right* argument.  An ascending chain of principal right ideals therefore
gives a strictly descending sequence in `WithBot Ordinal`.  (The `⊤` value handles the zero ideal,
whose generator has degree `⊥`.)

It is the same non-cancellativity of ordinal addition that breaks Cohn's weak-algorithm argument
on the left which makes this work on the right. -/
theorem wellFoundedGT_isPrincipal_op :
    WellFoundedGT {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal} := by
  classical
  set gen : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal} → (MonoidAlgebra k S)ᵐᵒᵖ :=
    fun I => @Submodule.IsPrincipal.generator _ _ _ _ _ I.val I.property with hgen
  have hspan : ∀ I : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal},
      Ideal.span {gen I} = I.val := fun I =>
    @Submodule.IsPrincipal.span_singleton_generator _ _ _ _ _ I.val I.property
  have hmemgen : ∀ I : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal}, gen I ∈ I.val := by
    intro I
    rw [← hspan I]
    exact Submodule.mem_span_singleton_self _
  have hgenzero : ∀ I : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal},
      gen I = 0 ↔ I.val = ⊥ := by
    intro I
    rw [← hspan I]
    simp
  set g : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal} → WithTop (WithBot Ordinal.{u}) :=
    fun I => if I.val = ⊥ then ⊤ else ((adeg (gen I).unop :
      WithBot Ordinal.{u}) : WithTop (WithBot Ordinal.{u})) with hg
  have key : ∀ I J : {I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ // I.IsPrincipal}, I < J → g J < g I := by
    intro I J hIJ
    have hJne : J.val ≠ ⊥ := by
      intro h
      have hlt : I.val < J.val := hIJ
      rw [h] at hlt
      exact absurd hlt (by simp)
    have hgJ : g J = ((adeg (gen J).unop : WithBot Ordinal.{u}) :
        WithTop (WithBot Ordinal.{u})) := by simp [hg, hJne]
    by_cases hI : I.val = ⊥
    · rw [hgJ, show g I = ⊤ from by simp [hg, hI]]
      exact WithTop.coe_lt_top _
    have hgI : g I = ((adeg (gen I).unop : WithBot Ordinal.{u}) :
        WithTop (WithBot Ordinal.{u})) := by simp [hg, hI]
    set b := gen J with hb
    set a := gen I with ha
    have hamem : a ∈ J.val := hIJ.le (hmemgen I)
    rw [← hspan J] at hamem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hamem
    have hcu : b.unop * c.unop = a.unop := by
      have hcb : c * b = a := by simpa [smul_eq_mul] using hc
      exact congrArg MulOpposite.unop hcb
    have hazero : a ≠ 0 := fun h => hI ((hgenzero I).1 h)
    have hbzero : b ≠ 0 := fun h => hJne ((hgenzero J).1 h)
    have hadd : adeg a.unop = adeg b.unop + adeg c.unop := by rw [← hcu, adeg_mul]
    have hcne : adeg c.unop ≠ ⊥ := by
      intro h
      rw [h, WithBot.add_bot] at hadd
      exact hazero (MulOpposite.unop_injective (adeg_eq_bot_iff.1 hadd))
    have hle : ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg c.unop := by
      cases hcc : adeg c.unop with
      | bot => exact absurd hcc hcne
      | coe o => exact_mod_cast (bot_le : (0 : Ordinal.{u}) ≤ o)
    have hcpos : ((0 : Ordinal.{u}) : WithBot Ordinal.{u}) < adeg c.unop := by
      rcases lt_or_eq_of_le hle with h1 | h1
      · exact h1
      exfalso
      obtain ⟨v, hv⟩ := isUnit_of_adeg_eq_zero h1.symm
      have hJI : J.val ≤ I.val := by
        rw [← hspan J, Ideal.span_le, Set.singleton_subset_iff]
        have hbval : b = (MulOpposite.op (↑v⁻¹ : MonoidAlgebra k S)) * a := by
          apply MulOpposite.unop_injective
          rw [MulOpposite.unop_mul, MulOpposite.unop_op, ← hcu, ← hv, mul_assoc,
            Units.mul_inv, mul_one]
        rw [← hb, hbval, ← hspan I]
        exact Ideal.mul_mem_left _ _ (Submodule.mem_span_singleton_self a)
      exact absurd (lt_of_lt_of_le
        (show (I.val : Ideal (MonoidAlgebra k S)ᵐᵒᵖ) < J.val from hIJ) hJI) (lt_irrefl _)
    have hstrict : adeg b.unop < adeg a.unop := by
      rw [hadd]
      cases hbb : adeg b.unop with
      | bot => exact absurd (adeg_eq_bot_iff.1 hbb) (fun h => hbzero (MulOpposite.unop_injective h))
      | coe o =>
        cases hcc : adeg c.unop with
        | bot => rw [hcc] at hcpos; exact absurd hcpos (by simp)
        | coe p =>
          rw [← WithBot.coe_add, WithBot.coe_lt_coe]
          have hp : 0 < p := by rw [hcc] at hcpos; exact_mod_cast hcpos
          simpa using (add_lt_add_iff_left o).2 hp
    rw [hgI, hgJ, WithTop.coe_lt_coe]
    exact hstrict
  refine Subrelation.wf (r := InvImage (· < ·) g) (fun {x y} h => key y x h) (InvImage.wf g ?_)
  exact wellFounded_lt (α := WithTop (WithBot Ordinal.{u}))

/-- **Cohn's transfinite degree function on `kS`** (Cohn 2006 p. 173), carried over to the
opposite ring so that it is a `TransfiniteDegree` in this file's mirrored sense: `T.3` mirrored
on `(kS)ᵐᵒᵖ` unfolds to Cohn's own `w (a b) ≥ w a` on `kS`. -/
noncomputable def opDegree (k S : Type u) [Field k] [Monoid S] [IsCohnMonoid S] :
    TransfiniteDegree (MonoidAlgebra k S)ᵐᵒᵖ where
  deg x := adeg x.unop
  deg_eq_bot x := by
    rw [adeg_eq_bot_iff]
    exact ⟨fun h => MulOpposite.unop_injective h, fun h => by rw [h]; rfl⟩
  deg_one := adeg_one
  deg_sub_le x y := adeg_sub_le _ _
  le_deg_mul {b} hb a :=
    adeg_le_adeg_mul a.unop b.unop fun h => hb (MulOpposite.unop_injective h)

@[simp] theorem opDegree_deg (x : (MonoidAlgebra k S)ᵐᵒᵖ) :
    (opDegree k S).deg x = adeg x.unop := rfl

end MonoidAlgebraDegree

/-! ## Step 3: left transductions and Cohn's Lemma 2.10.2(i)

Cohn 2006 p. 173.  For `u ∈ S`, the **left transduction** `a ↦ a*` at `u` extracts the
left cofactor of `u`: `(a*)(s) = a(s u)`, i.e. `Finsupp.comapDomain (· * u)`, which is legitimate
because `S` is cancellative.  Cohn's **Lemma 2.10.2(i)** then says

`(a b)* = a b* + (terms of degree < w a)`,

which is `adeg_ltrans_mul_sub_lt` below.  The monomial case splits on whether `u` is a right
factor of the monomial: if `v = r u` the identity is *exact* (`ltrans_mul_single_of_rightDvd`),
and otherwise `b* = 0` while the left-hand side drops strictly below `w a`
(`adeg_ltrans_mul_single_lt` — this is the substantive half, and it needs only rigidity on the
left).  The structure mirrors `DartLean.FA.degFn_rtrans_mul_sub_lt`
(`DartLean/Slop/FreeAlgebra/FreeAlgebraFir.lean`), the `ℕ`-valued right-transduction analogue. -/

section LeftTransduction

open MonoidAlgebra

variable {k : Type u} [Field k] {S : Type u} [Monoid S] [IsCohnMonoid S]

/-- **The left transduction at `u`** (Cohn p. 173): the left cofactor of `u`, characterised by
`(ltrans u a).coeff s = a.coeff (s * u)`. -/
noncomputable def ltrans (u : S) (a : MonoidAlgebra k S) : MonoidAlgebra k S :=
  ofCoeff (Finsupp.comapDomain (· * u) a.coeff
    (Set.injOn_of_injective fun _ _ h => mul_right_cancel h))

@[simp] theorem coeff_ltrans (u : S) (a : MonoidAlgebra k S) (s : S) :
    (ltrans u a).coeff s = a.coeff (s * u) := rfl

theorem support_ltrans (u : S) (a : MonoidAlgebra k S) :
    (ltrans (k := k) u a).coeff.support = a.coeff.support.preimage (· * u)
      (Set.injOn_of_injective fun _ _ h => mul_right_cancel h) := rfl

@[simp] theorem ltrans_zero (u : S) : ltrans (k := k) u (0 : MonoidAlgebra k S) = 0 :=
  coeff_injective (Finsupp.ext fun s => by simp)

theorem ltrans_add (u : S) (a b : MonoidAlgebra k S) :
    ltrans u (a + b) = ltrans (k := k) u a + ltrans u b :=
  coeff_injective (Finsupp.ext fun s => by simp)

theorem ltrans_smul (u : S) (r : k) (a : MonoidAlgebra k S) :
    ltrans u (r • a) = r • ltrans (k := k) u a :=
  coeff_injective (Finsupp.ext fun s => by simp)

theorem ltrans_sum {ι : Type*} (u : S) (s : Finset ι) (f : ι → MonoidAlgebra k S) :
    ltrans u (∑ i ∈ s, f i) = ∑ i ∈ s, ltrans (k := k) u (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ltrans_add, ih]

omit [IsCohnMonoid S] in
/-- Right multiplication by the scalar `single 1 c` is the scalar action of `c`.  (The mirror of
`DartLean.FA.single_one_mul`.) -/
theorem mul_single_one_eq_smul (x : MonoidAlgebra k S) (c : k) :
    x * single (1 : S) c = c • x := by
  have h : single (1 : S) c = algebraMap k (MonoidAlgebra k S) c := by
    rw [Algebra.algebraMap_eq_smul_one, MonoidAlgebra.one_def, MonoidAlgebra.smul_single,
      _root_.smul_eq_mul, mul_one]
  rw [h, ← Algebra.commutes c x, ← Algebra.smul_def]

/-- Cohn's `w (a*) ≤ w a − w u`, in the form that avoids subtraction of ordinals:
`w (a*) + w u ≤ w a`. -/
theorem adeg_ltrans_add_le (u : S) (a : MonoidAlgebra k S) :
    adeg (ltrans (k := k) u a) + ((mdeg u : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ adeg a := by
  classical
  rcases eq_or_ne (ltrans (k := k) u a) 0 with h | h
  · rw [h, adeg_zero]; simp
  obtain ⟨s, hs, hsd⟩ := exists_mem_support_adeg h
  rw [← hsd]
  have hmem : s * u ∈ a.coeff.support := by
    rw [Finsupp.mem_support_iff, ← coeff_ltrans u a s, ← Finsupp.mem_support_iff]
    exact hs
  calc ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})
        + ((mdeg u : Ordinal.{u}) : WithBot Ordinal.{u})
      = ((mdeg (s * u) : Ordinal.{u}) : WithBot Ordinal.{u}) := by
        rw [← WithBot.coe_add, mdeg_mul]
    _ ≤ adeg a := mdeg_le_adeg hmem

/-- Transducing at `u` undoes right multiplication by `u`. -/
theorem ltrans_mul_single_self (u : S) (x : MonoidAlgebra k S) :
    ltrans u (x * single u (1 : k)) = x := by
  refine coeff_injective (Finsupp.ext fun s => ?_)
  rw [coeff_ltrans, coeff_mul_single_eq_coeff_mul s
    (fun m' _ => ⟨fun h => mul_right_cancel h, fun h => by rw [h]⟩), mul_one]

/-- Easy branch of Lemma 2.10.2(i): when `u` *is* a right factor of the monomial, the transduction
identity is exact, `(a · r u)* = a · r`. -/
theorem ltrans_mul_single_of_rightDvd (u r : S) (c : k) (a : MonoidAlgebra k S) :
    ltrans u (a * single (r * u) c) = a * single r c := by
  rw [show single (r * u) c = single r c * single u (1 : k) by
        rw [single_mul_single, mul_one], ← mul_assoc, ltrans_mul_single_self]

theorem ltrans_single_of_rightDvd (u r : S) (c : k) :
    ltrans (k := k) u (single (r * u) c) = single r c := by
  simpa using ltrans_mul_single_of_rightDvd (k := k) u r c 1

/-- Hard branch, monomial case: if `u` is not a right factor of `v`, the transduction of `v` is
`0`. -/
theorem ltrans_single_of_not_rightDvd {u v : S} (hnd : ¬ ∃ r : S, v = r * u) (c : k) :
    ltrans (k := k) u (single v c) = 0 := by
  classical
  refine coeff_injective (Finsupp.ext fun s => ?_)
  rw [coeff_ltrans, coeff_single, Finsupp.single_apply,
    ite_eq_right (fun h : v = s * u => hnd ⟨s, h⟩)]
  simp

/-- **Cohn's Lemma 2.10.2(i), the substantive half** (Cohn 2006 p. 173): if `u` is not a right
factor of `v`, then `(a · v)*` has degree strictly below `w a`.

This is where rigidity does the work: a support element `s` of `(a v)*` has `s u = p v` for some
`p ∈ supp a`, so `s` and `p` both left-divide `s u` and are therefore comparable.  `p ≤ s` would
make `u` a right factor of `v`; hence `s < p` strictly, and `mdeg s < mdeg p ≤ w a`. -/
theorem adeg_ltrans_mul_single_lt (u v : S) (hnd : ¬ ∃ r : S, v = r * u)
    (a : MonoidAlgebra k S) (ha : a ≠ 0) (c : k) :
    adeg (ltrans (k := k) u (a * single v c)) < adeg a := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · rw [single_zero, mul_zero, ltrans_zero, adeg_zero]
    simpa [bot_lt_iff_ne_bot, adeg_eq_bot_iff] using ha
  rw [adeg, Finset.sup_lt_iff (by simpa [bot_lt_iff_ne_bot, adeg_eq_bot_iff] using ha)]
  intro s hs
  have hmem : s * u ∈ (a * single v c).coeff.support := by
    rw [Finsupp.mem_support_iff, ← coeff_ltrans u (a * single v c) s, ← Finsupp.mem_support_iff]
    exact hs
  rw [support_coeff_mul_single a c (fun y => by simp [hc]) v] at hmem
  obtain ⟨p, hp, hpv⟩ := Finset.mem_map.1 hmem
  have hpv' : p * v = s * u := by simpa [mulRightEmbedding] using hpv
  have hsdvd : LeftDvd s (s * u) := LeftDvd.mul_right s u
  have hpdvd : LeftDvd p (s * u) := ⟨v, hpv'.symm⟩
  rcases leftDvd_total hpdvd hsdvd with h | h
  · obtain ⟨r, hr⟩ := h
    exact absurd ⟨r, mul_left_cancel (a := p) (by rw [hpv', hr, mul_assoc])⟩ hnd
  · obtain ⟨t, ht⟩ := h
    have ht1 : t ≠ 1 := by
      rintro rfl
      rw [mul_one] at ht
      subst ht
      exact hnd ⟨1, (mul_left_cancel (a := p) (by rw [hpv', one_mul])).symm⟩
    have hlt : mdeg s < mdeg p := mdeg_lt_mdeg ⟨⟨t, ht⟩, fun hd => by
      obtain ⟨t', ht'⟩ := hd
      have htt' : t * t' = 1 := by
        refine mul_left_cancel (a := s) ?_
        rw [mul_one, ← mul_assoc, ← ht, ← ht']
      exact ht1 (IsCohnMonoid.conical t t' htt')⟩
    calc ((mdeg s : Ordinal.{u}) : WithBot Ordinal.{u})
        < ((mdeg p : Ordinal.{u}) : WithBot Ordinal.{u}) := by exact_mod_cast hlt
      _ ≤ adeg a := mdeg_le_adeg hp

/-- Monomial case of Lemma 2.10.2(i), both branches together. -/
theorem adeg_ltrans_mul_single_sub_lt (u v : S) {a : MonoidAlgebra k S} (ha : a ≠ 0) (c : k) :
    adeg (ltrans u (a * single v c) - a * ltrans (k := k) u (single v c)) < adeg a := by
  by_cases hd : ∃ r : S, v = r * u
  · obtain ⟨r, rfl⟩ := hd
    rw [ltrans_mul_single_of_rightDvd, ltrans_single_of_rightDvd, sub_self, adeg_zero]
    simpa [bot_lt_iff_ne_bot, adeg_eq_bot_iff] using ha
  · rw [ltrans_single_of_not_rightDvd hd, mul_zero, sub_zero]
    exact adeg_ltrans_mul_single_lt u v hd a ha c

/-- **Cohn's Lemma 2.10.2(i)** (Cohn 2006 p. 173): `(a b)* = a b*` up to terms of degree
`< w a`.  Linearity in `b` reduces this to the monomial case. -/
theorem adeg_ltrans_mul_sub_lt (u : S) {a : MonoidAlgebra k S} (ha : a ≠ 0)
    (b : MonoidAlgebra k S) :
    adeg (ltrans u (a * b) - a * ltrans (k := k) u b) < adeg a := by
  induction b using MonoidAlgebra.induction_on with
  | of v =>
      rw [MonoidAlgebra.of_apply]
      exact adeg_ltrans_mul_single_sub_lt u v ha 1
  | add x y hx hy =>
      have hsplit : ltrans u (a * (x + y)) - a * ltrans (k := k) u (x + y)
          = (ltrans u (a * x) - a * ltrans (k := k) u x)
            + (ltrans u (a * y) - a * ltrans (k := k) u y) := by
        rw [mul_add, ltrans_add, ltrans_add, mul_add]
        abel
      rw [hsplit]
      exact lt_of_le_of_lt (adeg_add_le _ _) (max_lt hx hy)
  | smul r x hx =>
      have hsplit : ltrans u (a * (r • x)) - a * ltrans (k := k) u (r • x)
          = r • (ltrans u (a * x) - a * ltrans (k := k) u x) := by
        rw [mul_smul_comm, ltrans_smul, ltrans_smul, mul_smul_comm, smul_sub]
      rw [hsplit]
      exact lt_of_le_of_lt (adeg_smul_le r _) hx

/-- **Cohn's `bₙ* = λ`** (Cohn 2006 p. 174): transducing `b` at a support element `v` that is
not a proper left multiple of any support element of `b` leaves a **scalar**, `single 1 (b v)`.

This is what the refined choice of `exists_rightDvd_maximal_adeg` buys, and it is exactly the step
that Cohn's own proof of Lemma 2.10.2(ii) gets wrong: with `v` merely of maximal *degree* the
transduction need not be a scalar (take `S = ⟨y, xᵢ | y xᵢ = x_{i−1}⟩`, `v = x₀` and
`b = x₀ + x_{−1}`; both terms have degree `ω`, yet `x_{−1} = y · x₀`, so `b* = 1 + y`).

No membership hypothesis on `v` is needed; when `v ∈ b.coeff.support` (the case of interest) the
scalar `b.coeff v` is non-zero, hence a unit of `k`. -/
theorem ltrans_eq_single_one_of_rightDvd_maximal {b : MonoidAlgebra k S} {v : S}
    (hvmax : ∀ u ∈ b.coeff.support, ∀ s : S, u = s * v → s = 1) :
    ltrans (k := k) v b = single (1 : S) (b.coeff v) := by
  classical
  refine coeff_injective (Finsupp.ext fun s => ?_)
  rw [coeff_ltrans, coeff_single, Finsupp.single_apply]
  rcases eq_or_ne s 1 with rfl | hs
  · simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hcon
    exact hs (hvmax (s * v) (Finsupp.mem_support_iff.2 hcon) s rfl)

/-! ### Steps 9–10: the descent step and the induction that repairs the argument after Lemma 2.10.2

Cohn 2006 pp. 173–174.  Given a `w`-dependent family `(aᵢ)` with coefficients `(bᵢ)`
and a listing `σ`, Cohn restricts to the indices attaining `α := maxᵢ w (aᵢ bᵢ)`, takes the
`σ`-last index `n` of maximal `w aᵢ` among them, transduces at a leading term `v` of `bₙ` and
reads off that `aₙ` is `w`-dependent on its `σ`-predecessors with coefficients `cᵢ = −λ⁻¹ bᵢ*`.

That is the **first** half of his (1); the **second** half, `w (aᵢ cᵢ) ≤ w aₙ`, he never checks,
and it can genuinely fail.  The bookkeeping only delivers `w (aᵢ cᵢ) + w v ≤ w aₙ + w v`, and
ordinal addition is not right-cancellative (`1 + ω = 0 + ω`).  In Cohn's own example monoid
`S = ⟨y, xᵢ | y xᵢ = x_{i−1}⟩` with `w (x_{i₁} ⋯ x_{i_r} yᵐ) = ω·r + m` (p. 175, the monoid of
`RING_000120`), take

`a₁ = 1`,  `a₂ = y`,  `a₃ = y²`,  `b₁ = x₋₃ − x₋₂`,  `b₂ = −x₋₂`,  `b₃ = x₀`.

Then `w (aᵢ bᵢ) = ω` for each `i` (as `y x₋₂ = x₋₃` and `y² x₀ = x₋₂`) and `∑ aᵢ bᵢ = 0`, so
`α = ω`; the degrees `w aᵢ = 0 < 1 < 2` force the listing, with `a₃` last.  Cohn's recipe gives
`v = x₀`, `λ = 1`, `b₁* = y³ − y²`, `b₂* = −y²`, `b₃* = 1`, and indeed
`a₃ − ∑_{i<3} aᵢ (−bᵢ*) = 0` has degree `−1 < 2 = w a₃`.  But
`w (a₁ · (−b₁*)) = w (a₂ · (−b₂*)) = 3 > 2 = w a₃`, so his side condition fails.  (`a₃ = a₂ · y`
*is* a dependence; just not via his coefficients.)  Choosing `v` right-divisibility-maximal in the
*union* of the supports does not help either: there that element is `x₋₃ = y³ x₀`, and
transducing at it gives `b₁* = 1`, `b₂* = b₃* = 0`, so `∑ aᵢ bᵢ* = 1` and no relation at all.

The repair is to make the failure of the side condition *itself* the inductive step: if some
`w (aᵢ cᵢ)` exceeds `w aₙ`, then `β := maxᵢ w (aᵢ cᵢ) > w aₙ ≥ w (∑ aᵢ cᵢ)`, so the **same**
family `(aᵢ)` with the **new** coefficients `(cᵢ)` is again `w`-dependent, and the measure drops:
`β + w v ≤ α` with `w v > 0` (were `w v = 0` the side condition would hold outright), hence
`β < β + w v ≤ α` by strict monotonicity of ordinal addition in its right argument.  So a
well-founded induction on `α : WithBot Ordinal` closes the gap, using only the *strict* right
cancellation `lt_of_wb_add_lt_add_right` — the weak form is false. -/
theorem exists_dep_of_relation {ι : Type u} [Fintype ι] (a : ι → MonoidAlgebra k S)
    (σ : ι → ℕ) (hσinj : Function.Injective σ)
    (hσref : ∀ i j, adeg (a i) < adeg (a j) → σ i < σ j) :
    ∀ (α : WithBot Ordinal.{u}) (b : ι → MonoidAlgebra k S),
      (Finset.univ.sup fun i => adeg (a i * b i)) = α →
      adeg (∑ i, a i * b i) < α →
      ∃ n : ι, ∃ c : ι → MonoidAlgebra k S,
        adeg (a n - ∑ j, (if σ j < σ n then a j else 0) * c j) < adeg (a n) ∧
        ∀ j, adeg ((if σ j < σ n then a j else 0) * c j) ≤ adeg (a n) := by
  classical
  intro α
  induction α using (wellFounded_lt (α := WithBot Ordinal.{u})).induction with
  | _ α ih =>
  intro b hsup hlt
  have hαbot : (⊥ : WithBot Ordinal.{u}) < α := lt_of_le_of_lt bot_le hlt
  -- the indices attaining the maximum `α`
  set T : Finset ι := {i ∈ Finset.univ | adeg (a i * b i) = α} with hTdef
  have hTmem : ∀ i ∈ T, adeg (a i * b i) = α := by
    intro i hi; simpa [hTdef] using hi
  have hTle : ∀ i, adeg (a i * b i) ≤ α := by
    intro i
    rw [← hsup]
    exact Finset.le_sup (f := fun i => adeg (a i * b i)) (Finset.mem_univ i)
  have hune : (Finset.univ : Finset ι).Nonempty := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset ι) with he | h
    · rw [← hsup, he, Finset.sup_empty] at hαbot
      exact absurd hαbot (lt_irrefl _)
    · exact h
  have hTne : T.Nonempty := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hune fun i => adeg (a i * b i)
    exact ⟨i, by simp [hTdef, ← hsup, ← hi]⟩
  have hTa : ∀ i ∈ T, a i ≠ 0 := by
    intro i hi h0
    have h := hTmem i hi
    rw [h0, zero_mul, adeg_zero] at h
    exact absurd h hαbot.ne
  have hTb : ∀ i ∈ T, b i ≠ 0 := by
    intro i hi h0
    have h := hTmem i hi
    rw [h0, mul_zero, adeg_zero] at h
    exact absurd h hαbot.ne
  -- the relation stays non-trivial after discarding the indices of lower degree
  have hltT : adeg (∑ i ∈ T, a i * b i) < α := by
    have hsplit : ∑ i ∈ T, a i * b i
        = (∑ i, a i * b i) - ∑ i ∈ Finset.univ \ T, a i * b i := by
      rw [eq_sub_iff_add_eq, add_comm, Finset.sum_sdiff (Finset.subset_univ T)]
    have hout : adeg (∑ i ∈ Finset.univ \ T, a i * b i) < α := by
      refine lt_of_le_of_lt (adeg_sum_le (Finset.univ \ T) _) ?_
      rw [Finset.sup_lt_iff hαbot]
      intro i hi
      refine lt_of_le_of_ne (hTle i) fun heq => ?_
      exact absurd (by simp [hTdef, heq]) (Finset.mem_sdiff.1 hi).2
    rw [hsplit]
    exact lt_of_le_of_lt (adeg_sub_le _ _) (max_lt hlt hout)
  -- the `σ`-last index of maximal `w aᵢ` inside `T`
  set M : WithBot Ordinal.{u} := T.sup fun i => adeg (a i) with hM
  set T' : Finset ι := {i ∈ T | adeg (a i) = M} with hT'def
  have hT'ne : T'.Nonempty := by
    obtain ⟨i, hi, hiM⟩ := Finset.exists_mem_eq_sup T hTne fun i => adeg (a i)
    exact ⟨i, by simp [hT'def, hi, hM, ← hiM]⟩
  obtain ⟨n, hnT', hnmax⟩ := Finset.exists_max_image T' σ hT'ne
  have hnmem : n ∈ T ∧ adeg (a n) = M := by
    have h := hnT'
    rw [hT'def, Finset.mem_filter] at h
    exact h
  have hnT : n ∈ T := hnmem.1
  have hnM : adeg (a n) = M := hnmem.2
  have hσlt : ∀ i ∈ T, i ≠ n → σ i < σ n := by
    intro i hi hne'
    rcases lt_or_eq_of_le (Finset.le_sup (f := fun i => adeg (a i)) hi : adeg (a i) ≤ M)
      with h | h
    · exact hσref i n (hnM ▸ h)
    · have hiT' : i ∈ T' := by
        rw [hT'def, Finset.mem_filter]
        exact ⟨hi, h⟩
      exact lt_of_le_of_ne (hnmax i hiT') fun he => hne' (hσinj he)
  have hbotn : (⊥ : WithBot Ordinal.{u}) < adeg (a n) := by
    simpa [bot_lt_iff_ne_bot, adeg_eq_bot_iff] using hTa n hnT
  -- the transduction: `v` maximal in `supp (b n)` both for degree and for right divisibility
  obtain ⟨v, hv, hvd, hvmax⟩ := exists_rightDvd_maximal_adeg (hTb n hnT)
  have hlam0 : (b n).coeff v ≠ 0 := Finsupp.mem_support_iff.1 hv
  have hbn : ltrans (k := k) v (b n) = single (1 : S) ((b n).coeff v) :=
    ltrans_eq_single_one_of_rightDvd_maximal hvmax
  have hα : α = adeg (a n) + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) := by
    rw [← hTmem n hnT, adeg_mul, hvd]
  -- Lemma 2.10.2(i): the transduction is multiplicative up to degree `< w aᵢ`
  have hE : ∀ i ∈ T,
      adeg (ltrans v (a i * b i) - a i * ltrans (k := k) v (b i)) < adeg (a n) := by
    intro i hi
    refine lt_of_lt_of_le (adeg_ltrans_mul_sub_lt v (hTa i hi) (b i)) ?_
    rw [hnM]
    exact Finset.le_sup (f := fun i => adeg (a i)) hi
  have hsum1 : ltrans v (∑ i ∈ T, a i * b i)
      = (∑ i ∈ T, a i * ltrans (k := k) v (b i))
        + ∑ i ∈ T, (ltrans v (a i * b i) - a i * ltrans (k := k) v (b i)) := by
    rw [ltrans_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by abel
  have hA : adeg (ltrans (k := k) v (∑ i ∈ T, a i * b i)) < adeg (a n) := by
    refine lt_of_wb_add_lt_add_right
      (c := ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u})) ?_
    calc adeg (ltrans (k := k) v (∑ i ∈ T, a i * b i))
          + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u})
        ≤ adeg (∑ i ∈ T, a i * b i) := adeg_ltrans_add_le v _
      _ < α := hltT
      _ = adeg (a n) + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) := hα
  have hB : adeg (∑ i ∈ T, (ltrans v (a i * b i) - a i * ltrans (k := k) v (b i)))
      < adeg (a n) := by
    refine lt_of_le_of_lt (adeg_sum_le T _) ?_
    rw [Finset.sup_lt_iff hbotn]
    exact hE
  have hC : adeg (∑ i ∈ T, a i * ltrans (k := k) v (b i)) < adeg (a n) := by
    have heq : (∑ i ∈ T, a i * ltrans (k := k) v (b i))
        = ltrans v (∑ i ∈ T, a i * b i)
          - ∑ i ∈ T, (ltrans v (a i * b i) - a i * ltrans (k := k) v (b i)) := by
      rw [hsum1]; abel
    rw [heq]
    exact lt_of_le_of_lt (adeg_sub_le _ _) (max_lt hA hB)
  -- split off the `n`-th term and divide by the leading coefficient `λ`
  set Tsum : MonoidAlgebra k S := ∑ i ∈ T.erase n, a i * ltrans (k := k) v (b i) with hTsumdef
  have hsplit0 : (∑ i ∈ T, a i * ltrans (k := k) v (b i)) = (b n).coeff v • a n + Tsum := by
    rw [hTsumdef, ← Finset.add_sum_erase T _ hnT, hbn, mul_single_one_eq_smul]
  obtain ⟨c, hc⟩ : ∃ c : ι → MonoidAlgebra k S, ∀ i,
      c i = if i ∈ T.erase n then -(((b n).coeff v)⁻¹ • ltrans (k := k) v (b i)) else 0 :=
    ⟨_, fun _ => rfl⟩
  have hc0 : ∀ j, j ∉ T.erase n → c j = 0 := by
    intro j hj
    rw [hc j, ite_eq_right hj]
  have hif : ∀ j, (if σ j < σ n then a j else 0) * c j = a j * c j := by
    intro j
    by_cases hj : j ∈ T.erase n
    · have hwj : σ j < σ n := hσlt j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
      rw [ite_eq_left hwj]
    · rw [hc0 j hj, mul_zero, mul_zero]
  have hsumC : (∑ j, a j * c j) = -(((b n).coeff v)⁻¹ • Tsum) := by
    rw [← Finset.sum_subset (Finset.subset_univ (T.erase n))
      (fun i _ hi => by rw [hc0 i hi, mul_zero])]
    rw [hTsumdef, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hc j, ite_eq_left hj, mul_neg, mul_smul_comm]
  have hgoal1 : adeg (a n - ∑ j, (if σ j < σ n then a j else 0) * c j) < adeg (a n) := by
    rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hif j), hsumC, sub_neg_eq_add]
    have heq : a n + ((b n).coeff v)⁻¹ • Tsum
        = ((b n).coeff v)⁻¹ • ((b n).coeff v • a n + Tsum) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hlam0, one_smul]
    rw [heq, ← hsplit0]
    exact lt_of_le_of_lt (adeg_smul_le _ _) hC
  by_cases hcase : ∀ j, adeg (a j * c j) ≤ adeg (a n)
  · -- Cohn's side condition holds: `n` is the required index
    exact ⟨n, c, hgoal1, fun j => by rw [hif j]; exact hcase j⟩
  -- Cohn's side condition fails: the new family is again dependent, with a smaller measure
  rw [not_forall] at hcase
  obtain ⟨j₁, hj₁'⟩ := hcase
  have hj₁ : adeg (a n) < adeg (a j₁ * c j₁) := not_le.1 hj₁'
  set β : WithBot Ordinal.{u} := Finset.univ.sup fun j => adeg (a j * c j) with hβ
  have hβgt : adeg (a n) < β :=
    lt_of_lt_of_le hj₁ (Finset.le_sup (f := fun j => adeg (a j * c j)) (Finset.mem_univ j₁))
  have hβbot : β ≠ ⊥ := fun h => absurd (h ▸ hβgt) (by simp)
  have hTsumle : adeg Tsum ≤ adeg (a n) := by
    have heq : Tsum = ((b n).coeff v • a n + Tsum) - (b n).coeff v • a n := by abel
    rw [heq, ← hsplit0]
    exact le_trans (adeg_sub_le _ _)
      (max_le (le_of_lt hC) (le_trans (adeg_smul_le _ _) le_rfl))
  have hnewlt : adeg (∑ j, a j * c j) < β := by
    rw [hsumC, adeg_neg]
    exact lt_of_le_of_lt (le_trans (adeg_smul_le _ _) hTsumle) hβgt
  have hdrop : ∀ j, adeg (a j * c j)
      + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ α := by
    intro j
    by_cases hj : j ∈ T.erase n
    · have hcj : adeg (c j) ≤ adeg (ltrans (k := k) v (b j)) := by
        rw [hc j, ite_eq_left hj, adeg_neg]
        exact adeg_smul_le _ _
      calc adeg (a j * c j) + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u})
          = adeg (a j) + adeg (c j) + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) := by
            rw [adeg_mul]
        _ ≤ adeg (a j) + adeg (ltrans (k := k) v (b j))
              + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) :=
            wb_add_le_add_right (wb_add_le_add_left hcj _) _
        _ = adeg (a j) + (adeg (ltrans (k := k) v (b j))
              + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u})) := add_assoc _ _ _
        _ ≤ adeg (a j) + adeg (b j) := wb_add_le_add_left (adeg_ltrans_add_le v (b j)) _
        _ = adeg (a j * b j) := (adeg_mul _ _).symm
        _ = α := hTmem j (Finset.mem_of_mem_erase hj)
    · rw [hc0 j hj, mul_zero, adeg_zero, WithBot.bot_add]
      exact bot_le
  have hvpos : (0 : Ordinal.{u}) < mdeg v := by
    rcases eq_or_ne v 1 with rfl | hv1
    · exfalso
      have hm0 : ((mdeg (1 : S) : Ordinal.{u}) : WithBot Ordinal.{u}) = 0 := by
        rw [mdeg_one]; exact WithBot.coe_zero
      have hbn0 : adeg (b n) = 0 := by rw [← hvd, hm0]
      have hα' : α = adeg (a n) := by
        rw [← hTmem n hnT, adeg_mul, hbn0, add_zero]
      have hd := hdrop j₁
      rw [hm0, add_zero, hα'] at hd
      exact absurd hd (not_le.2 hj₁)
    · exact mdeg_pos hv1
  have hβlt : β < α := by
    obtain ⟨j₀, -, hj₀⟩ :=
      Finset.exists_mem_eq_sup Finset.univ hune fun j => adeg (a j * c j)
    have h1 : β + ((mdeg v : Ordinal.{u}) : WithBot Ordinal.{u}) ≤ α := by
      rw [hβ, hj₀]; exact hdrop j₀
    refine lt_of_lt_of_le ?_ h1
    cases hbb : β with
    | bot => exact absurd hbb hβbot
    | coe o =>
      rw [← WithBot.coe_add, WithBot.coe_lt_coe]
      simpa using (add_lt_add_iff_left o).2 hvpos
  exact ih β hβlt c hβ.symm hnewlt

end LeftTransduction

/-! ## Step 4: the transfinite weak algorithm for `kS`

Cohn's Theorem 2.10.3 proper, assembled from steps 1–3 above (the transfinite degree of `S`, the
degree of `kS` with its additivity, and the left transduction calculus with Lemma 2.10.2(i)) and
from `Cohn.exists_dep_of_relation`, which repairs the argument after Lemma 2.10.2.  Nothing happens here beyond
unopping: `(opDegree k S)`-dependence of `(Uᵢ)` with coefficients `(Cᵢ)` *is* Cohn's right-handed
dependence of `(aᵢ) = ((Uᵢ)ᵘⁿᵒᵖ)` with coefficients `(bᵢ) = ((Cᵢ)ᵘⁿᵒᵖ)`. -/

section WeakAlgebra

open MonoidAlgebra

variable (k S : Type u) [Field k] [Monoid S] [IsCohnMonoid S]

/-- **Cohn's transfinite weak algorithm for the monoid algebra** (Cohn 2006 p. 174), stated
on `(kS)ᵐᵒᵖ` so that it is the *right*-handed statement about `kS` that Cohn proves.

Unopping turns the mirrored statement into Cohn's own right-handed one — `w = adeg`,
`aᵢ = (Uᵢ)ᵘⁿᵒᵖ`, `bᵢ = (Cᵢ)ᵘⁿᵒᵖ`, `w (Cᵢ Uᵢ) = adeg (aᵢ bᵢ)` — and
`Cohn.exists_dep_of_relation` is exactly that statement, proved by the well-founded induction on
`maxᵢ adeg (aᵢ bᵢ)` that repairs Cohn's argument after Lemma 2.10.2. -/
theorem hasTransfiniteWeakAlgorithm_opDegree :
    (opDegree k S).HasTransfiniteWeakAlgorithm := by
  classical
  intro ι _ U hdep σ hσinj hσref
  rcases hdep with ⟨i, hi⟩ | ⟨C, hCdep⟩
  · exact ⟨i, Or.inl hi⟩
  obtain ⟨a, ha⟩ : ∃ a : ι → MonoidAlgebra k S, ∀ i, a i = (U i).unop :=
    ⟨fun i => (U i).unop, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ι → MonoidAlgebra k S, ∀ i, b i = (C i).unop :=
    ⟨fun i => (C i).unop, fun _ => rfl⟩
  have hmul : ∀ i, (C i * U i).unop = a i * b i := by
    intro i; rw [ha, hb]; rfl
  have hdegU : ∀ i, (opDegree k S).deg (U i) = adeg (a i) := by
    intro i; rw [opDegree_deg, ha]
  have hdegCU : ∀ i, (opDegree k S).deg (C i * U i) = adeg (a i * b i) := by
    intro i; rw [opDegree_deg, hmul i]
  have hσref' : ∀ i j, adeg (a i) < adeg (a j) → σ i < σ j := fun i j h =>
    hσref i j (by rw [hdegU, hdegU]; exact h)
  have hlt : adeg (∑ i, a i * b i) < Finset.univ.sup fun i => adeg (a i * b i) := by
    have h1 : (∑ i, a i * b i) = (∑ i, C i * U i).unop := by
      rw [Finset.unop_sum]
      exact (Finset.sum_congr rfl fun i _ => hmul i).symm
    have h2 : (Finset.univ.sup fun i => adeg (a i * b i))
        = Finset.univ.sup fun i => (opDegree k S).deg (C i * U i) :=
      Finset.sup_congr rfl fun i _ => (hdegCU i).symm
    rw [h1, h2]
    exact hCdep
  obtain ⟨n, c, h1, h2⟩ := exists_dep_of_relation a σ hσinj hσref' _ b rfl hlt
  have hunopif : ∀ j, ((if σ j < σ n then U j else 0 : (MonoidAlgebra k S)ᵐᵒᵖ)).unop
      = if σ j < σ n then a j else 0 := by
    intro j
    by_cases h : σ j < σ n <;> simp [h, ha]
  refine ⟨n, Or.inr ⟨fun j => MulOpposite.op (c j), ?_, ?_⟩⟩
  · have hconv : (U n - ∑ j, MulOpposite.op (c j) * (if σ j < σ n then U j else 0)).unop
        = a n - ∑ j, (if σ j < σ n then a j else 0) * c j := by
      rw [MulOpposite.unop_sub, Finset.unop_sum, ← ha n]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [MulOpposite.unop_mul, MulOpposite.unop_op, hunopif j]
    simp only [opDegree_deg]
    rw [hconv, ← ha n]
    exact h1
  · intro j
    simp only [opDegree_deg]
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, hunopif j, ← ha n]
    exact h2 j

/-- Every **right** ideal of `kS` is free (Theorem 2.10.1 applied to `opDegree`). -/
theorem free_op_ideal (I : Ideal (MonoidAlgebra k S)ᵐᵒᵖ) :
    Module.Free (MonoidAlgebra k S)ᵐᵒᵖ I :=
  (opDegree k S).free_of_hasTransfiniteWeakAlgorithm (hasTransfiniteWeakAlgorithm_opDegree k S) I

/-- The augmentation `kS → k`, `s ↦ 1`. -/
noncomputable def aug : MonoidAlgebra k S →+* k :=
  (MonoidAlgebra.lift k k S (1 : S →* k)).toRingHom

omit [IsCohnMonoid S] in
/-- `kS` and its opposite have invariant basis number, because the augmentation maps them to the
field `k`: `k` has IBN, and IBN pulls back along any ring homomorphism
(`DartLean/Slop/Regular/OreIBN.lean`).  This replaces Cohn's own induction on `(w a₁, …, w aₙ)`
(Cohn 2006 p. 172), which is not needed for a monoid algebra. -/
theorem invariantBasisNumber_op : InvariantBasisNumber (MonoidAlgebra k S)ᵐᵒᵖ :=
  invariantBasisNumber_of_ringHom ((aug k S).fromOpposite fun _ _ => mul_comm _ _)

end WeakAlgebra

end Cohn

/-- **Cohn's Theorem 2.10.3** (Cohn 2006 §2.10, p. 174):

> "*Let `S` be a conical rigid monoid with right `ACC₁`. Then the monoid algebra `kS` satisfies
> the right transfinite weak algorithm relative to the partial ordering by left divisibility,
> and hence is a right fir.*"

This is DART's `CITE_000386` for `RING_000120` (`PROP_000093`, `right = TRUE`); Cohn's example
immediately after the theorem, on p. 175, is exactly `RING_000120`.  Cohn's sides are kept
literal here (`right` `ACC₁` on `S` ↦ `P_93.right`), per this repo's rule that DART rule side
codes are transcribed literally.

The ingredients are the transfinite degree by left divisibility (`Cohn.mdeg`,
`Cohn.adeg`, `Cohn.opDegree`), Theorem 2.10.1
(`TransfiniteDegree.free_of_hasTransfiniteWeakAlgorithm`), the `InvariantBasisNumber` half
(`Cohn.invariantBasisNumber_op`), and the weak algorithm itself
(`Cohn.hasTransfiniteWeakAlgorithm_opDegree`), whose proof departs from Cohn's pp. 173–174 — see
the section "Steps 9–10" above for the defect in his argument and the repair. -/
theorem P_93_right_monoidAlgebra {k : Type u} [Field k] {S : Type u} [Monoid S]
    (hcon : IsConicalMonoid S) (hrig : IsRigidMonoid S) (hacc : MonoidRightACC1 S) :
    P_93.right (MonoidAlgebra k S) := by
  have : IsCohnMonoid S := ⟨hcon, hrig, hacc⟩
  exact ⟨Cohn.free_op_ideal k S, Cohn.invariantBasisNumber_op k S⟩

/-- **`kS` has ACC on principal right ideals** for `S` a conical rigid monoid with right `ACC₁`
(`PROP_000088`, right half).

Unlike Cohn's Theorem 2.10.3 (`P_93_right_monoidAlgebra`), this needs **no** weak algorithm: it
follows from additivity of Cohn's transfinite degree, `Cohn.adeg_mul`, which Cohn never states.
See `Cohn.wellFoundedGT_isPrincipal_op`. -/
theorem P_88_right_monoidAlgebra {k : Type u} [Field k] {S : Type u} [Monoid S]
    (hcon : IsConicalMonoid S) (hrig : IsRigidMonoid S) (hacc : MonoidRightACC1 S) :
    P_88.right (MonoidAlgebra k S) := by
  have : IsCohnMonoid S := ⟨hcon, hrig, hacc⟩
  exact Cohn.wellFoundedGT_isPrincipal_op

end DartLean
