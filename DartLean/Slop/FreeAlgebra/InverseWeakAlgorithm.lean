module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

/-!
# Cohn's inverse weak algorithm

This file develops P. M. Cohn's *inverse weak algorithm* (P. M. Cohn, *Free Ideal Rings and Localization in General Rings*, New Mathematical Monographs 3 (2006) §2.9) far enough
to prove **Theorem 2.9.5** in the form needed here: a **complete inversely filtered ring
satisfying the inverse weak algorithm is a semifir** — every finitely generated one-sided ideal
is free.

The inverse filtration is measured by an *order* function `ord : R → ℕ∞` (Cohn's `v`), with
`ord 0 = ⊤`, `min (ord x) (ord y) ≤ ord (x - y)` and `ord x + ord y ≤ ord (x * y)`
(Cohn `I.1`–`I.3`).  Every notion of `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean` reappears with the
inequalities reversed; the combinatorial shape is unchanged, because a family is listed in
weakly increasing *order* here just as it is listed in weakly increasing *degree* there, and in
both cases dependence is on the predecessors of the listing.

## Why this cannot be `DartLean.Filtration`

`Filtration R` of `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean` has value set `WithBot ℕ`, and an inverse
filtration is a filtration valued in the order-dual `(ℕ∞)ᵒᵈ`, which is not isomorphic to
`WithBot ℕ` as an ordered monoid.  The conclusions differ accordingly: the ordinary weak
algorithm makes *every* one-sided ideal free (a fir), the inverse weak algorithm only the
finitely generated ones (a semifir).  Indeed `ℚ⟪X, Y⟫` is a semifir and not a fir
(Cohn, op. cit., Exercise 3.3.9).

## Side convention

Exactly as in `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean`, Cohn's right-handed statements are mirrored:
`LeftDepOn` is Cohn's right dependence read in `Rᵐᵒᵖ`, and the conclusion is about Mathlib's
`Ideal R`, i.e. *left* ideals.

## Main definitions and results

* `DartLean.InvFiltration R` — Cohn's `I.1`–`I.3`.
* `InvFiltration.IsComplete` — every sequence whose increments have order `→ ∞` has a limit.
* `InvFiltration.LeftDepOn`, `LeftDepOnSet`, `LeftDep`, `StronglyLeftDep`, `HasIWA`.
* `InvFiltration.exists_reduction` — **Cohn's Lemma 2.9.3**: modulo a finite set `S`, any `a`
  can be corrected to an element that is `0` or `v`-independent of `S`.  This is where
  completeness is used: the correction is the limit of a convergent sequence.
* `InvFiltration.exists_goodFam` — **Cohn's Lemma 2.9.4**: any finite set generates the same
  left ideal as a family listed in weakly increasing order, none of whose members is
  `v`-dependent on its predecessors.
* `InvFiltration.free_of_fg` — **Cohn's Theorem 2.9.5**: with completeness and the inverse weak
  algorithm, every finitely generated left ideal is free.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

/-- An **inverse filtration** on a ring, in Cohn's sense (Cohn 2006 §2.9, `I.1`–`I.3`). -/
structure InvFiltration (R : Type u) [Ring R] where
  /-- The order function of the inverse filtration. -/
  ord : R → ℕ∞
  /-- `I.1`: only `0` has order `∞`. -/
  ord_eq_top : ∀ x : R, ord x = ⊤ ↔ x = 0
  /-- Normalisation: `1` has order `0`. -/
  ord_one : ord 1 = 0
  /-- `I.2`. -/
  le_ord_sub : ∀ x y : R, min (ord x) (ord y) ≤ ord (x - y)
  /-- `I.3`. -/
  le_ord_mul : ∀ x y : R, ord x + ord y ≤ ord (x * y)

namespace InvFiltration

variable (v : InvFiltration R)

@[simp] theorem ord_zero : v.ord 0 = ⊤ := (v.ord_eq_top 0).2 rfl

theorem ord_ne_top {x : R} (hx : x ≠ 0) : v.ord x ≠ ⊤ := fun h => hx ((v.ord_eq_top x).1 h)

theorem eq_zero_of_ord_eq_top {x : R} (hx : v.ord x = ⊤) : x = 0 := (v.ord_eq_top x).1 hx

theorem ord_lt_top {x : R} (hx : x ≠ 0) : v.ord x < ⊤ := lt_top_iff_ne_top.2 (v.ord_ne_top hx)

@[simp] theorem ord_neg (x : R) : v.ord (-x) = v.ord x := by
  refine le_antisymm ?_ ?_
  · simpa using v.le_ord_sub 0 (-x)
  · simpa using v.le_ord_sub 0 x

theorem le_ord_add (x y : R) : min (v.ord x) (v.ord y) ≤ v.ord (x + y) := by
  simpa using v.le_ord_sub x (-y)

theorem le_ord_sum {ι : Type*} (s : Finset ι) (f : ι → R) :
    (s.inf fun i => v.ord (f i)) ≤ v.ord (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.inf_insert]
      exact le_trans (min_le_min le_rfl ih) (v.le_ord_add _ _)

/-- An element of order at least every natural number is `0`: the filtration is separated. -/
theorem eq_zero_of_forall_le {x : R} (h : ∀ n : ℕ, (n : ℕ∞) ≤ v.ord x) : x = 0 := by
  refine v.eq_zero_of_ord_eq_top ?_
  by_contra hne
  set y := v.ord x with hy
  lift y to ℕ using hne with n
  have h2 := h (n + 1)
  rw [Nat.cast_le] at h2
  omega

/-- **Completeness**: a sequence whose successive increments have order tending to `∞`
converges.  (Cohn, op. cit. §2.9: `R̂ = C/N`.) -/
def IsComplete : Prop :=
  ∀ b : ℕ → R, (∀ k : ℕ, (k : ℕ∞) ≤ v.ord (b (k + 1) - b k)) →
    ∃ l : R, ∀ k : ℕ, (k : ℕ∞) ≤ v.ord (l - b k)

/-! ## Dependence -/

/-- Cohn (1) of Cohn 2006 §2.4, read for an inverse filtration and mirrored to the left:
`a` is **left `v`-dependent** on the family `u` if `a = 0`, or there are coefficients `c` with
`ord a < ord (a - ∑ cᵢ uᵢ)` and `ord a ≤ ord cᵢ + ord uᵢ` for every `i`. -/
def LeftDepOn {ι : Type u} [Fintype ι] (a : R) (u : ι → R) : Prop :=
  a = 0 ∨ ∃ c : ι → R, v.ord a < v.ord (a - ∑ i, c i * u i) ∧
    ∀ i, v.ord a ≤ v.ord (c i) + v.ord (u i)

/-- `a` is left `v`-dependent on the **set** `S`. -/
def LeftDepOnSet (a : R) (S : Set R) : Prop :=
  a = 0 ∨ ∃ (t : Finset R) (c : R → R), ↑t ⊆ S ∧
    v.ord a < v.ord (a - ∑ s ∈ t, c s * s) ∧ ∀ s ∈ t, v.ord a ≤ v.ord (c s) + v.ord s

/-- Cohn (2) of Cohn 2006 §2.4, read for an inverse filtration and mirrored: the family
`u` is **left `v`-dependent**. -/
def LeftDep {ι : Type u} [Fintype ι] (u : ι → R) : Prop :=
  (∃ i, u i = 0) ∨ ∃ c : ι → R,
    (Finset.univ.inf fun i => v.ord (c i) + v.ord (u i)) < v.ord (∑ i, c i * u i)

/-- Cohn's **strong left `v`-dependence**, read for an inverse filtration: however the family is
listed in weakly increasing order, some member is left `v`-dependent on its predecessors. -/
def StronglyLeftDep {ι : Type u} [Fintype ι] (u : ι → R) : Prop :=
  ∀ w : ι → ℕ, Function.Injective w → (∀ i j, v.ord (u i) < v.ord (u j) → w i < w j) →
    ∃ i, v.LeftDepOn (u i) fun j => if w j < w i then u j else 0

/-- Cohn's **inverse weak algorithm** (Cohn 2006 §2.9): every left `v`-dependent family is
strongly left `v`-dependent. -/
def HasIWA : Prop :=
  ∀ (ι : Type u) [Fintype ι] (u : ι → R), v.LeftDep u → v.StronglyLeftDep u

/-! ### Basic lemmas on dependence -/

theorem leftDepOnSet_self {a : R} {S : Set R} (ha : a ∈ S) (ha0 : a ≠ 0) :
    v.LeftDepOnSet a S := by
  classical
  refine Or.inr ⟨{a}, fun _ => 1, by simpa using ha, ?_, ?_⟩
  · simp only [Finset.sum_singleton, one_mul, sub_self, v.ord_zero]
    exact v.ord_lt_top ha0
  · intro s hs
    rw [Finset.mem_singleton] at hs
    subst hs
    simp [v.ord_one]

theorem leftDepOnSet_mono {a : R} {S T : Set R} (hST : S ⊆ T) (h : v.LeftDepOnSet a S) :
    v.LeftDepOnSet a T := by
  rcases h with h | ⟨t, c, hts, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨t, c, hts.trans hST, h1, h2⟩

/-- Dependence on a `0`-padded subfamily of an *injective* family is dependence on the set of
the retained entries. -/
theorem leftDepOnSet_of_leftDepOn_filter {ι : Type u} [Fintype ι] {a : R} {u : ι → R}
    (hu : Function.Injective u) {p : ι → Prop} [DecidablePred p] {S : Set R}
    (hS : ∀ i, p i → u i ∈ S)
    (h : v.LeftDepOn a fun j => if p j then u j else 0) : v.LeftDepOnSet a S := by
  classical
  rcases h with h | ⟨c, hlt, hord⟩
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
    simpa [hi] using hord i


/-! ## ℕ∞ arithmetic -/

theorem min_add (x y z : ℕ∞) : min x y + z = min (x + z) (y + z) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (add_le_add h (le_refl z))]
  · rw [min_eq_right h, min_eq_right (add_le_add h (le_refl z))]

theorem le_of_add_le_add_nat {x y : ℕ∞} {n : ℕ} (h : x + (n : ℕ∞) ≤ y + (n : ℕ∞)) : x ≤ y :=
  (WithTop.add_le_add_iff_right (ENat.natCast_ne_top n)).1 h

theorem eq_of_add_nat_eq {x y : ℕ∞} {n : ℕ} (h : x + (n : ℕ∞) = y + (n : ℕ∞)) : x = y :=
  le_antisymm (le_of_add_le_add_nat (le_of_eq h)) (le_of_add_le_add_nat (le_of_eq h.symm))

theorem exists_nat_eq_of_ne_top {a : ℕ∞} (h : a ≠ ⊤) : ∃ n : ℕ, (n : ℕ∞) = a := by
  lift a to ℕ using h with n
  exact ⟨n, rfl⟩

/-! ## Cohn's Lemma 2.9.3 -/

/-- **Cohn's Lemma 2.9.3** (Cohn 2006 p. 159), mirrored to the left: over a *complete*
inversely filtered ring, any `a` can be corrected by a left combination of a finite set `S`,
with coefficients of the formal order that dependence demands, so that the result is either `0`
or left `v`-independent of `S`.

The proof is Cohn's: if the correction can never be finished, one obtains an infinite sequence
of corrections whose increments have order `→ ∞`; by completeness it converges, and the limit
corrects `a` all the way to `0`, contradicting the assumption that the process never
finishes. -/
theorem exists_reduction (hcomp : v.IsComplete) (a : R) (S : Finset R) :
    ∃ c : R → R, (∀ s ∈ S, v.ord a ≤ v.ord (c s) + v.ord s) ∧
      (a - ∑ s ∈ S, c s * s = 0 ∨ ¬ v.LeftDepOnSet (a - ∑ s ∈ S, c s * s) ↑S) := by
  classical
  by_contra hcon
  -- `xof c` is the corrected element, `adm c` the admissibility of the coefficients
  set xof : (R → R) → R := fun c => a - ∑ s ∈ S, c s * s with hxof
  set adm : (R → R) → Prop := fun c => ∀ s ∈ S, v.ord a ≤ v.ord (c s) + v.ord s with hadm
  have H : ∀ c : R → R, adm c → xof c ≠ 0 ∧ v.LeftDepOnSet (xof c) ↑S := by
    intro c hc
    by_contra h
    refine hcon ⟨c, hc, ?_⟩
    rcases not_and_or.1 h with h | h
    · exact Or.inl (not_not.1 h)
    · exact Or.inr h
  -- admissible coefficients cannot lower the order below that of `a`
  have hordx : ∀ c : R → R, adm c → v.ord a ≤ v.ord (xof c) := by
    intro c hc
    have h1 : v.ord a ≤ v.ord (∑ s ∈ S, c s * s) :=
      le_trans (Finset.le_inf fun s hs => le_trans (hc s hs) (v.le_ord_mul _ _))
        (v.le_ord_sum S _)
    exact le_trans (le_min (le_refl (v.ord a)) h1) (v.le_ord_sub a _)
  have hadm0 : adm 0 := by
    intro s _
    simp
  have ha0 : a ≠ 0 := by
    have := (H 0 hadm0).1
    simpa [hxof] using this
  -- `A` is the (finite) order of `a`
  obtain ⟨A, hA⟩ : ∃ A : ℕ, (A : ℕ∞) = v.ord a :=
    ⟨(v.ord a).toNat, by
      rcases (WithTop.ne_top_iff_exists (α := ℕ)).1 (v.ord_ne_top ha0) with ⟨n, hn⟩
      rw [← hn]; rfl⟩
  -- one step of the correction process
  have hxadd : ∀ c d : R → R, xof (c + d) = xof c - ∑ s ∈ S, d s * s := by
    intro c d
    simp only [hxof, Pi.add_apply]
    rw [show ∑ s ∈ S, (c s + d s) * s = ∑ s ∈ S, c s * s + ∑ s ∈ S, d s * s from by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => add_mul _ _ _]
    abel
  have hstep : ∀ c : R → R, ∃ d : R → R, adm c →
      ((∀ s ∈ S, v.ord (xof c) ≤ v.ord (d s) + v.ord s) ∧
        v.ord (xof c) < v.ord (xof (c + d))) := by
    intro c
    by_cases hc : adm c
    · obtain ⟨hne, hdep⟩ := H c hc
      rcases hdep with h | ⟨t, c', hts, hlt, hord⟩
      · exact absurd h hne
      refine ⟨fun s => if s ∈ t then c' s else 0, fun _ => ⟨?_, ?_⟩⟩
      · intro s hs
        by_cases hst : s ∈ t
        · simpa [hst] using hord s hst
        · simp [hst]
      · have hsum : ∑ s ∈ S, (if s ∈ t then c' s else 0) * s = ∑ s ∈ t, c' s * s := by
          rw [← Finset.sum_subset (fun s hs => hts hs)]
          · exact Finset.sum_congr rfl fun s hs => by simp [hs]
          · intro s _ hst; simp [hst]
        rw [hxadd, hsum]
        exact hlt
    · exact ⟨0, fun h => absurd h hc⟩
  choose D hD using hstep
  -- the sequence of successive corrections
  set Sq : ℕ → (R → R) := fun k => Nat.rec (motive := fun _ => R → R) 0 (fun _ c => c + D c) k
    with hSq
  have hSq0 : Sq 0 = 0 := rfl
  have hSqs : ∀ k, Sq (k + 1) = Sq k + D (Sq k) := fun k => rfl
  have hinv : ∀ k : ℕ, adm (Sq k) ∧ ((A + k : ℕ) : ℕ∞) ≤ v.ord (xof (Sq k)) := by
    intro k
    induction k with
    | zero =>
        refine ⟨by rw [hSq0]; exact hadm0, ?_⟩
        rw [hSq0]
        simpa [hA] using hordx 0 hadm0
    | succ k ih =>
        obtain ⟨hadmk, hbnd⟩ := ih
        obtain ⟨hdord, hprog⟩ := hD (Sq k) hadmk
        refine ⟨?_, ?_⟩
        · intro s hs
          have h1 : min (v.ord (Sq k s)) (v.ord (D (Sq k) s)) ≤ v.ord (Sq k s + D (Sq k) s) :=
            v.le_ord_add _ _
          have h2 := add_le_add h1 (le_refl (v.ord s))
          rw [min_add] at h2
          refine le_trans ?_ h2
          refine le_min (hadmk s hs) ?_
          refine le_trans ?_ (hdord s hs)
          rw [← hA]
          exact le_trans (by exact_mod_cast Nat.le_add_right A k) hbnd
        · have hne : ((A + k : ℕ) : ℕ∞) ≠ ⊤ := by simp
          have : ((A + k : ℕ) : ℕ∞) + 1 ≤ v.ord (xof (Sq (k + 1))) := by
            refine (ENat.add_one_le_iff hne).2 (lt_of_le_of_lt hbnd ?_)
            rw [hSqs k]
            exact hprog
          have hcast : ((A + (k + 1) : ℕ) : ℕ∞) = ((A + k : ℕ) : ℕ∞) + 1 := by push_cast; ring
          rw [hcast]
          exact this
  have hincr : ∀ (k : ℕ) (s : R), s ∈ S →
      ((A + k : ℕ) : ℕ∞) ≤ v.ord (Sq (k + 1) s - Sq k s) + v.ord s := by
    intro k s hs
    obtain ⟨hadmk, hbnd⟩ := hinv k
    obtain ⟨hdord, -⟩ := hD (Sq k) hadmk
    have hd : Sq (k + 1) s - Sq k s = D (Sq k) s := by rw [hSqs k]; simp
    rw [hd]
    exact le_trans hbnd (hdord s hs)
  -- the limit of the corrections
  have hlim : ∀ s : R, ∃ l : R, s ∈ S → s ≠ 0 →
      ∀ j : ℕ, (j : ℕ∞) ≤ v.ord (l - Sq j s) + v.ord s := by
    intro s
    by_cases hs : s ∈ S ∧ s ≠ 0
    · obtain ⟨hsS, hs0⟩ := hs
      obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℕ∞) = v.ord s :=
        ⟨(v.ord s).toNat, by
          rcases (WithTop.ne_top_iff_exists (α := ℕ)).1 (v.ord_ne_top hs0) with ⟨m, hm⟩
          rw [← hm]; rfl⟩
      have hcauchy : ∀ k : ℕ, (k : ℕ∞) ≤ v.ord (Sq (k + 1 + n) s - Sq (k + n) s) := by
        intro k
        have hk : k + 1 + n = k + n + 1 := by omega
        rw [hk]
        have h1 := hincr (k + n) s hsS
        rw [← hn] at h1
        have h2 : ((k : ℕ∞)) + (n : ℕ∞) ≤ v.ord (Sq (k + n + 1) s - Sq (k + n) s) + (n : ℕ∞) := by
          refine le_trans ?_ h1
          have hc2 : ((k : ℕ∞)) + (n : ℕ∞) = ((k + n : ℕ) : ℕ∞) := by push_cast; ring
          rw [hc2]
          have : k + n ≤ A + (k + n) := by omega
          exact_mod_cast this
        exact le_of_add_le_add_nat h2
      obtain ⟨l, hl⟩ := hcomp (fun k => Sq (k + n) s) hcauchy
      refine ⟨l, fun _ _ j => ?_⟩
      by_cases hjn : n ≤ j
      · have h1 := hl (j - n)
        rw [Nat.sub_add_cancel hjn] at h1
        have h2 := add_le_add h1 (le_refl (v.ord s))
        refine le_trans ?_ h2
        rw [← hn]
        have hc3 : ((j - n : ℕ) : ℕ∞) + (n : ℕ∞) = ((j - n + n : ℕ) : ℕ∞) := by push_cast; ring
        rw [hc3, Nat.sub_add_cancel hjn]
      · have hjn' : (j : ℕ∞) ≤ v.ord s := by
          rw [← hn]; exact_mod_cast Nat.le_of_lt (Nat.lt_of_not_le hjn)
        exact le_trans hjn' le_add_self
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hs⟩
  choose L hL using hlim
  -- the limit is admissible and corrects `a` to `0`
  have hLadm : adm L := by
    intro s hs
    by_cases hs0 : s = 0
    · simp [hs0]
    obtain ⟨hadmA, hbndA⟩ := hinv A
    have h1 : min (v.ord (L s - Sq A s)) (v.ord (Sq A s)) ≤ v.ord (L s) := by
      have := v.le_ord_add (L s - Sq A s) (Sq A s)
      simpa using this
    have h2 := add_le_add h1 (le_refl (v.ord s))
    rw [min_add] at h2
    refine le_trans ?_ h2
    refine le_min ?_ (hadmA s hs)
    rw [← hA]
    exact hL s hs hs0 A
  have hLzero : xof L = 0 := by
    refine v.eq_zero_of_forall_le fun m => ?_
    obtain ⟨hadmm, hbndm⟩ := hinv m
    have hxe : xof L = xof (Sq m) - ∑ s ∈ S, (L s - Sq m s) * s := by
      simp only [hxof]
      rw [show ∑ s ∈ S, (L s - Sq m s) * s = ∑ s ∈ S, (L s * s - Sq m s * s) from
        Finset.sum_congr rfl fun s _ => sub_mul _ _ _, Finset.sum_sub_distrib]
      abel
    rw [hxe]
    refine le_trans (le_min ?_ ?_) (v.le_ord_sub _ _)
    · refine le_trans ?_ hbndm
      exact_mod_cast Nat.le_add_left m A
    · refine le_trans (Finset.le_inf fun s hs => ?_) (v.le_ord_sum S _)
      by_cases hs0 : s = 0
      · simp [hs0]
      · exact le_trans (hL s hs hs0 m) (v.le_ord_mul _ _)
  exact (H L hLadm).1 hLzero


/-! ## Cohn's Lemma 2.9.4 -/

/-- A **good family**: listed in weakly increasing order, no member zero, and no member left
`v`-dependent on its predecessors.  This is the outcome of Cohn's Lemma 2.9.4
(Cohn 2006 p. 159), mirrored to the left. -/
def GoodFam {k : ℕ} (b : Fin k → R) : Prop :=
  (∀ i, b i ≠ 0) ∧ (∀ i j : Fin k, i ≤ j → v.ord (b i) ≤ v.ord (b j)) ∧
    (∀ i : Fin k, ¬ v.LeftDepOnSet (b i) (b '' {j | j < i}))

variable {v}

theorem snoc_image_lt_castSucc {α : Type*} {k : ℕ} (b : Fin k → α) (x : α) (i : Fin k) :
    (Fin.snoc b x : Fin (k + 1) → α) '' {j | j < i.castSucc} = b '' {j | j < i} := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hjl : j ≠ Fin.last k := by
      intro h; rw [h] at hj; simp [Fin.lt_def] at hj; omega
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hjl
    exact ⟨j', Fin.castSucc_lt_castSucc_iff.1 hj, by simp⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j.castSucc, Fin.castSucc_lt_castSucc_iff.2 hj, by simp⟩

theorem snoc_image_lt_last {α : Type*} {k : ℕ} (b : Fin k → α) (x : α) :
    (Fin.snoc b x : Fin (k + 1) → α) '' {j | j < Fin.last k} = Set.range b := by
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_of_lt hj)
    exact ⟨j', by simp⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j.castSucc, by simp [Fin.castSucc_lt_last], by simp⟩

variable (v)

/-- **Cohn's Lemma 2.9.4** (Cohn 2006 p. 159), mirrored to the left, in accumulator form:
a partially processed good family `b` together with a finite set `A` of leftovers, each of which
is `0` or already left `v`-independent of `b` and of order at least that of every member of `b`,
can be completed to a good family generating the same left ideal.

The induction is Cohn's: pick a leftover of least order, append it to `b`, and use
`InvFiltration.exists_reduction` to make every remaining leftover `0` or `v`-independent of the
enlarged family.  Reduction can only increase orders, so the family stays sorted. -/
theorem exists_goodFam_aux (hcomp : v.IsComplete) :
    ∀ (N : ℕ) (A : Finset R), A.card ≤ N → ∀ (k : ℕ) (b : Fin k → R), v.GoodFam b →
      (∀ s ∈ A, s = 0 ∨ ¬ v.LeftDepOnSet s (Set.range b)) →
      (∀ (i : Fin k) (s : R), s ∈ A → s ≠ 0 → v.ord (b i) ≤ v.ord s) →
      ∃ (m : ℕ) (c : Fin m → R), v.GoodFam c ∧
        Ideal.span (Set.range c) = Ideal.span (Set.range b ∪ ↑A) := by
  classical
  intro N
  induction N with
  | zero =>
      intro A hA k b hb _ _
      have : A = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hA)
      subst this
      exact ⟨k, b, hb, by simp⟩
  | succ N ih =>
      intro A hA k b hb h4 h5
      -- discard `0` from the leftovers
      by_cases hz : (0 : R) ∈ A
      · have hcard : (A.erase 0).card ≤ N := by
          have := Finset.card_erase_of_mem hz
          omega
        obtain ⟨m, c, hc, hspan⟩ := ih (A.erase 0) hcard k b hb
          (fun s hs => h4 s (Finset.mem_of_mem_erase hs))
          (fun i s hs => h5 i s (Finset.mem_of_mem_erase hs))
        refine ⟨m, c, hc, ?_⟩
        rw [hspan]
        have hAins : (↑A : Set R) = insert 0 ↑(A.erase 0) := by
          ext x
          simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase]
          constructor
          · intro hx
            by_cases h : x = 0
            · exact Or.inl h
            · exact Or.inr ⟨h, hx⟩
          · rintro (rfl | ⟨-, hx⟩)
            exacts [hz, hx]
        rw [hAins, Set.union_insert, ← Ideal.submodule_span_eq, ← Ideal.submodule_span_eq,
          Submodule.span_insert_zero]
      · rcases A.eq_empty_or_nonempty with rfl | hne
        · exact ⟨k, b, hb, by simp⟩
        obtain ⟨a₀, ha₀A, ha₀min⟩ := A.exists_min_image v.ord hne
        have ha₀0 : a₀ ≠ 0 := fun h => hz (h ▸ ha₀A)
        obtain ⟨hb1, hb2, hb3⟩ := hb
        -- the enlarged family
        set b' : Fin (k + 1) → R := Fin.snoc b a₀ with hb'
        have hb'cast : ∀ i : Fin k, b' i.castSucc = b i := fun i => by simp [hb']
        have hb'last : b' (Fin.last k) = a₀ := by simp [hb']
        have hrange : Set.range b' = insert a₀ (Set.range b) := by rw [hb', Fin.range_snoc]
        have hb'le : ∀ i : Fin (k + 1), v.ord (b' i) ≤ v.ord a₀ := by
          intro i
          induction i using Fin.lastCases with
          | last => rw [hb'last]
          | cast i => rw [hb'cast]; exact h5 i a₀ ha₀A ha₀0
        have hgood' : v.GoodFam b' := by
          refine ⟨?_, ?_, ?_⟩
          · intro i
            induction i using Fin.lastCases with
            | last => rw [hb'last]; exact ha₀0
            | cast i => rw [hb'cast]; exact hb1 i
          · intro i j hij
            induction j using Fin.lastCases with
            | last => rw [hb'last]; exact hb'le i
            | cast j =>
                induction i using Fin.lastCases with
                | last =>
                    exact absurd (lt_of_le_of_lt hij (Fin.castSucc_lt_last j))
                      (lt_irrefl _)
                | cast i =>
                    rw [hb'cast, hb'cast]
                    exact hb2 i j (Fin.castSucc_le_castSucc_iff.1 hij)
          · intro i
            induction i using Fin.lastCases with
            | last =>
                rw [hb'last, snoc_image_lt_last]
                exact (h4 a₀ ha₀A).resolve_left ha₀0
            | cast i =>
                rw [hb'cast, snoc_image_lt_castSucc]
                exact hb3 i
        -- reduce every remaining leftover modulo the enlarged family
        set S' : Finset R := Finset.image b' Finset.univ with hS'
        have hS'coe : (↑S' : Set R) = Set.range b' := by
          rw [hS', Finset.coe_image, Finset.coe_univ, Set.image_univ]
        have hred : ∀ s : R, ∃ c : R → R, (∀ t ∈ S', v.ord s ≤ v.ord (c t) + v.ord t) ∧
            (s - ∑ t ∈ S', c t * t = 0 ∨ ¬ v.LeftDepOnSet (s - ∑ t ∈ S', c t * t) ↑S') :=
          fun s => v.exists_reduction hcomp s S'
        choose CO hCO1 hCO2 using hred
        set red : R → R := fun s => s - ∑ t ∈ S', CO s t * t with hredef
        have hordred : ∀ s : R, v.ord s ≤ v.ord (red s) := by
          intro s
          refine le_trans (le_min (le_refl _) ?_) (v.le_ord_sub s _)
          exact le_trans (Finset.le_inf fun t ht => le_trans (hCO1 s t ht) (v.le_ord_mul _ _))
            (v.le_ord_sum S' _)
        set A' : Finset R := (A.erase a₀).image red with hA'
        have hcard : A'.card ≤ N := by
          have h1 : A'.card ≤ (A.erase a₀).card := Finset.card_image_le
          have h2 := Finset.card_erase_of_mem ha₀A
          omega
        have h4' : ∀ s ∈ A', s = 0 ∨ ¬ v.LeftDepOnSet s (Set.range b') := by
          intro s hs
          simp only [hA', Finset.mem_image, Finset.mem_erase] at hs
          obtain ⟨t, -, rfl⟩ := hs
          rcases hCO2 t with h | h
          · exact Or.inl h
          · exact Or.inr (by rw [← hS'coe]; exact h)
        have h5' : ∀ (i : Fin (k + 1)) (s : R), s ∈ A' → s ≠ 0 → v.ord (b' i) ≤ v.ord s := by
          intro i s hs _
          simp only [hA', Finset.mem_image, Finset.mem_erase] at hs
          obtain ⟨t, ⟨-, htA⟩, rfl⟩ := hs
          exact le_trans (hb'le i) (le_trans (ha₀min t htA) (hordred t))
        obtain ⟨m, c, hc, hspan⟩ := ih A' hcard (k + 1) b' hgood' h4' h5'
        · refine ⟨m, c, hc, ?_⟩
          rw [hspan]
          refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
          · rintro x (hx | hx)
            · rw [hrange] at hx
              rcases hx with rfl | hx
              · exact Ideal.subset_span (Or.inr ha₀A)
              · exact Ideal.subset_span (Or.inl hx)
            · simp only [hA', Finset.coe_image, Set.mem_image, Finset.mem_coe,
                Finset.mem_erase] at hx
              obtain ⟨s, ⟨-, hsA⟩, rfl⟩ := hx
              refine Ideal.sub_mem _ (Ideal.subset_span (Or.inr hsA)) (Submodule.sum_mem _ ?_)
              intro t ht
              refine Ideal.mul_mem_left _ _ ?_
              have : t ∈ Set.range b' := hS'coe ▸ (Finset.mem_coe.2 ht)
              rw [hrange] at this
              rcases this with rfl | ht'
              · exact Ideal.subset_span (Or.inr ha₀A)
              · exact Ideal.subset_span (Or.inl ht')
          · rintro x (hx | hx)
            · exact Ideal.subset_span (Or.inl (by rw [hrange]; exact Or.inr hx))
            · rw [Finset.mem_coe] at hx
              by_cases hxa : x = a₀
              · subst hxa
                exact Ideal.subset_span (Or.inl (by rw [hrange]; exact Set.mem_insert _ _))
              · have hxred : red x ∈ A' := by
                  rw [hA']
                  exact Finset.mem_image_of_mem red (Finset.mem_erase.2 ⟨hxa, hx⟩)
                have hxeq : x = red x + ∑ t ∈ S', CO x t * t := by
                  simp only [hredef]
                  abel
                rw [hxeq]
                refine Ideal.add_mem _ (Ideal.subset_span (Or.inr (Finset.mem_coe.2 hxred)))
                  (Submodule.sum_mem _ fun t ht => Ideal.mul_mem_left _ _ ?_)
                exact Ideal.subset_span (Or.inl (hS'coe ▸ (Finset.mem_coe.2 ht)))


/-! ## Cohn's Theorem 2.9.5 -/

theorem not_leftDepOnSet_empty {a : R} (ha : a ≠ 0) : ¬ v.LeftDepOnSet a ∅ := by
  rintro (h | ⟨t, c, hts, hlt, -⟩)
  · exact ha h
  · rw [Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 hts)] at hlt
    simp at hlt

/-- A good family is linearly independent: a nontrivial relation would make it left
`v`-dependent, and the inverse weak algorithm would then exhibit a member depending on its
predecessors. -/
theorem linearIndependent_of_goodFam (hIWA : v.HasIWA) {m : ℕ} {c : Fin m → R}
    (hc : v.GoodFam c) : LinearIndependent R c := by
  classical
  obtain ⟨hc1, hc2, hc3⟩ := hc
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hc3 j (v.leftDepOnSet_self ⟨i, h, hij⟩ (hc1 j))
    · exact hc3 i (v.leftDepOnSet_self ⟨j, h, hij.symm⟩ (hc1 i))
  rw [Fintype.linearIndependent_iff]
  intro g hg i₀
  by_contra hg0
  set U : ULift.{u} (Fin m) → R := fun i => c i.down with hU
  set G : ULift.{u} (Fin m) → R := fun i => g i.down with hG
  have hUinj : Function.Injective U := fun i j hij =>
    ULift.down_injective (hinj hij)
  have hsum : ∀ f : Fin m → R, ∑ i : ULift.{u} (Fin m), f i.down = ∑ i, f i :=
    fun f => Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl
  have hdep : v.LeftDep U := by
    refine Or.inr ⟨G, ?_⟩
    have hz : ∑ i : ULift.{u} (Fin m), G i * U i = 0 := by
      have h1 : (∑ i : ULift.{u} (Fin m), G i * U i)
          = ∑ i : ULift.{u} (Fin m), (fun j => g j * c j) i.down := rfl
      rw [h1, hsum (fun j => g j * c j)]
      simpa [smul_eq_mul] using hg
    rw [hz, v.ord_zero]
    refine lt_of_le_of_lt (Finset.inf_le (Finset.mem_univ (ULift.up i₀))) ?_
    exact WithTop.add_lt_top.2 ⟨v.ord_lt_top hg0, v.ord_lt_top (hc1 i₀)⟩
  have hwinj : Function.Injective fun j : ULift.{u} (Fin m) => (j.down : ℕ) := by
    intro i j hij
    exact ULift.down_injective (Fin.val_injective hij)
  have hwmono : ∀ i j : ULift.{u} (Fin m),
      v.ord (U i) < v.ord (U j) → (i.down : ℕ) < (j.down : ℕ) := by
    intro i j hlt
    by_contra hcon
    exact absurd (hc2 j.down i.down (by simpa [Fin.le_def] using Nat.le_of_not_lt hcon))
      (not_le.2 hlt)
  obtain ⟨i, hi⟩ := hIWA (ULift.{u} (Fin m)) U hdep _ hwinj hwmono
  refine hc3 i.down ?_
  refine v.leftDepOnSet_of_leftDepOn_filter hUinj
    (S := c '' {l | l < i.down}) (fun j hj => ⟨j.down, ?_, rfl⟩) hi
  exact Fin.lt_def.mpr hj

/-- **Cohn's Theorem 2.9.5** (Cohn 2006 p. 160), mirrored to the left: a complete inversely
filtered ring satisfying the inverse weak algorithm is a **semifir** — every finitely generated
left ideal is free. -/
theorem free_of_fg (hcomp : v.IsComplete) (hIWA : v.HasIWA) (I : Ideal R) (hI : I.FG) :
    Module.Free R I := by
  classical
  obtain ⟨s, hs⟩ := hI
  have hbempty : Set.range (fun i : Fin 0 => (0 : R)) = (∅ : Set R) := by
    simp [Set.range_eq_empty]
  obtain ⟨m, c, hc, hspan⟩ := v.exists_goodFam_aux hcomp s.card s le_rfl 0
    (fun i : Fin 0 => (0 : R))
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (fun x hx => by
      by_cases hx0 : x = 0
      · exact Or.inl hx0
      · exact Or.inr (by rw [hbempty]; exact v.not_leftDepOnSet_empty hx0))
    (fun i => i.elim0)
  rw [hbempty, Set.empty_union] at hspan
  have hIeq : Ideal.span (Set.range c) = I := by
    rw [hspan, ← hs]
  have hli := v.linearIndependent_of_goodFam hIWA hc
  have hbasis := Module.Basis.span hli
  rw [Ideal.submodule_span_eq, hIeq] at hbasis
  exact Module.Free.of_basis hbasis

end InvFiltration

end DartLean
