module

public import DartLean.Slop.FreeAlgebra.WeakAlgorithm
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section

/-!
# Cohn's universal rings `V_{m,n}` and their length filtration

`V_{m,n}` is the `ℤ`-algebra on an `m × n` matrix of generators `A = (a_{iv})` and an `n × m`
matrix `B = (b_{vk})` subject to `AB = I_m` and `BA = I_n` (P. M. Cohn, *Some remarks on the
invariant basis property*, Topology **5** (1966) 215–228, Cohn 1966, §5 formulas
(4)–(7)).  It is the universal example of a ring without invariant basis number, and Cohn's
Theorem 5.2 computes its dependence number, `λ(V_{m,n}) = m`; with Proposition 4.1 and its
corollary (`Filtration.isDomain_of_oneTerm` in `DartLean/Slop/FreeAlgebra/WeakAlgorithm.lean`) this makes
`V_{m,n}` an **integral domain whenever `m ≥ 2`**.

## What this file does

Rather than fix a model of `V_{m,n}`, everything is stated for an arbitrary ring `R` presented
by the `α_{m,n}` relations: a `CohnPres m n R` bundles a surjective ring homomorphism
`φ : ℤ⟨a_{iv}, b_{vk}⟩ → R` satisfying the two matrix relations, together with the one instance
of the universal property that is actually used (the field `rep`: the canonical representation
`CohnNF.rho` on the module of irreducible words factors through `R`, which is what pins `R`
down as `V_{m,n}` rather than some proper quotient of it).
`DartLean/Slop/Rings/R_79/Def.lean` instantiates this at DART's `RING_000079 = V_{2,3}`; no
isomorphism-transport is needed because the generator type `CohnGen 2 3` is definitionally
`Gen_79`.

### `CohnNF` — Cohn's normal form, formalized

Cohn 1966 p. 221: a word in the generators is in **normal form** (with respect to the
suffix `1`) when it contains no factor `a_{i1} b_{1k}` and no factor `b_{h1} a_{1j}`, and Cohn's
moves

  (8) `a_{i1} b_{1k} ↦ δ_{ik} - ∑_{v ≠ 1} a_{iv} b_{vk}`,
  (9) `b_{h1} a_{1j} ↦ δ_{hj} - ∑_{μ ≠ 1} b_{hμ} a_{μj}`

reduce every word to a unique normal form.  Cohn deduces uniqueness from a general result of
universal algebra; here it is obtained the concrete way, as a *representation*, following the
pattern of `DartLean/Slop/Rings/R_112/NormalForm.lean`:

* `CohnNF.Bad`, `CohnNF.Irr` — the forbidden factors and the irreducible words.  The one
  structural fact used throughout is that `Bad g h` depends on `g` only through its **second**
  index and on `h` only through its **first** index, so neither move (8) nor (9) can create a
  new forbidden factor at the outer ends (`irr_cons_inl_congr`, `irr_cons_inr_congr`).  This is
  Cohn's "the reduction steps do not interfere".
* `CohnNF.actw`, `CohnNF.op` — left multiplication by a generator, read off from (8), (9).  No
  recursion is needed.
* `CohnNF.Nsub` — the span of the irreducible words.  The restriction is essential: the
  relations `AB = I`, `BA = I` are **false** on a reducible basis word.
* `CohnNF.opN_AB`, `CohnNF.opN_BA`, `CohnNF.rho` — the relations hold on `Nsub`, giving the
  representation `ρ : ℤ⟨a, b⟩ → End_ℤ(Nsub)`.
* `CohnPres.Phi`, `CohnPres.ev`, **`CohnPres.PhiN_ev`** and **`CohnPres.ev_eq_zero_iff`** — the
  normal form and its faithfulness: `y = ∑_l (ev y)_l · l` over irreducible words `l`, and
  `ev` is injective.  So the irreducible words are a `ℤ`-basis of `V_{m,n}`.

### The filtration

* `CohnPres.Fil d` — the `ℤ`-span of the images of the words of length `≤ d`.  This is Cohn's
  filtration of `V_{m,n}`: he defines it as "the degree in the generators of the normal form of
  an element" (Cohn 1966 p. 223), and that is the same thing, because the reduction moves
  (8), (9) do not raise the degree, so the normal form of an element realizes the least degree
  of any expression for it.
* `CohnPres.deg`, `CohnPres.filtration` — the resulting `Filtration R` (Cohn's `V.1`–`V.4`),
  proved in full.
* `CohnNF.mdeg`, `CohnPres.nfdeg` — the degree of a normal form, and
  `CohnPres.deg_eq_nfdeg`: it *is* Cohn's filtration.
* `CohnPres.ev_mul_coeff` — the coefficient formula for the top degree of a product: only the
  two letters at the junction matter, so the top-degree part of `x y` is computed by the
  multiplication of the associated graded ring `ℤ⟨a, b⟩/(AB, BA)`, whose structure constants
  are `CohnNF.coeff_aa`, `CohnNF.coeff_bb`, `CohnNF.coeff_ab`, `CohnNF.coeff_ba`.
* `CohnPres.deg_mul` (via `CohnPres.nfdeg_mul`) — **Cohn's Theorem 5.2** in the case `r = 1`:
  the filtration is a *valuation*, `deg (x * y) = deg x + deg y`, whenever `2 ≤ m ≤ n`.
  Equivalently, `gr V_{m,n} = ℤ⟨a, b⟩/(AB, BA)` is a domain.  The proof splits on whether the
  top words of `x` end in an `a` or a `b` and those of `y` begin with an `a` or a `b`:
  `CohnPres.le_nfdeg_mul_ab` (which uses `n ≥ 2`), `CohnPres.le_nfdeg_mul_ba` (which uses
  `m ≥ 2`, Cohn's "normal form with respect to the suffix `μ`"), and the two easy cases in
  `CohnPres.le_nfdeg_mul`.  It fails for `m = 1`, where `BA = 0` in the graded ring.
* `Filtration.hasNTermWeakAlgorithm_one_of_deg_mul` — the converse of
  `Filtration.deg_mul_of_oneTerm`: an exactly multiplicative filtration has the one-term weak
  algorithm.  (Cohn, Proposition 4.1: `λ_v(R) > 1` *iff* `v` is a valuation.  Only the forward
  direction is in `WeakAlgorithm.lean`.)
* `CohnPres.isDomain` — the corollary, `IsDomain R` for `2 ≤ m ≤ n`.

Note on the numbering: Cohn's dependence number `λ_v(R)` is the *least* `n` for which some
`v`-dependent `n`-element set fails to be strongly `v`-dependent, so `WeakAlgorithm.lean`'s
`Filtration.depNum` is `λ_v - 1`; `HasNTermWeakAlgorithm v 1` is Cohn's `λ_v(R) > 1`.
-/

namespace DartLean

/-! ## The one-term weak algorithm from exact multiplicativity -/

namespace Filtration

variable {R : Type u} [Ring R] (v : Filtration R)

/-- **Converse of `Filtration.deg_mul_of_oneTerm`** (Cohn 1966 Proposition 4.1, the
"only if" half): if the filtration `v` is exactly multiplicative — a *valuation* in Cohn's
terminology — then it has the one-term weak algorithm, i.e. `λ_v(R) > 1`. -/
theorem hasNTermWeakAlgorithm_one_of_deg_mul
    (hmul : ∀ x y : R, v.deg (x * y) = v.deg x + v.deg y) :
    v.HasNTermWeakAlgorithm 1 := by
  intro ι _ u hcard hdep
  -- The dependence hypothesis is contradictory unless some `u i` vanishes.
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 hcard
  rcases hdep with ⟨i, hi⟩ | ⟨c, hc⟩
  · -- Some member of the family is zero: it is (vacuously) dependent on its predecessors.
    exact fun w _ _ => ⟨i, Or.inl hi⟩
  · exfalso
    rcases isEmpty_or_nonempty ι with hemp | ⟨⟨i₀⟩⟩
    · rw [Finset.univ_eq_empty] at hc
      simp at hc
    · have huniv : (Finset.univ : Finset ι) = {i₀} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun j _ => ?_⟩
        exact Subsingleton.elim j i₀
      rw [huniv, Finset.sum_singleton, Finset.sup_singleton, hmul] at hc
      exact absurd hc (lt_irrefl _)

end Filtration

/-! ## The generators of `V_{m,n}` -/

/-- The `2mn` generators of Cohn's `V_{m,n}`: the entries `a_{iv}` of the `m × n` matrix `A`
(`Sum.inl`) and the entries `b_{vk}` of the `n × m` matrix `B` (`Sum.inr`). -/
abbrev CohnGen (m n : ℕ) : Type := (Fin m × Fin n) ⊕ (Fin n × Fin m)

variable {m n : ℕ}

/-- The free `ℤ`-algebra on the generators. -/
abbrev CohnFree (m n : ℕ) : Type := FreeAlgebra ℤ (CohnGen m n)

/-- The generator `a_{iv}`, in the free algebra. -/
def cohnA (i : Fin m) (v : Fin n) : CohnFree m n := FreeAlgebra.ι ℤ (Sum.inl (i, v))

/-- The generator `b_{vk}`, in the free algebra. -/
def cohnB (v : Fin n) (k : Fin m) : CohnFree m n := FreeAlgebra.ι ℤ (Sum.inr (v, k))

/-! ## Cohn's normal form for `V_{m,n}` -/

namespace CohnNF

variable {m n : ℕ}

/-- Cohn's **forbidden factors** for the normal form with respect to the suffix `1`
(Cohn 1966 p. 221): a product `a_{i1} b_{1k}` or `b_{h1} a_{1j}`, written here with
`0`-based `Fin` indices.  Note that `Bad g h` depends on `g` only through its *second* index
and on `h` only through its *first* index. -/
def Bad : CohnGen m n → CohnGen m n → Prop
  | Sum.inl (_, v), Sum.inr (w, _) => (v : ℕ) = 0 ∧ (w : ℕ) = 0
  | Sum.inr (_, i), Sum.inl (j, _) => (i : ℕ) = 0 ∧ (j : ℕ) = 0
  | Sum.inl _, Sum.inl _ => False
  | Sum.inr _, Sum.inr _ => False

/-- A word is **irreducible** (in Cohn's normal form) if it has no forbidden factor. -/
def Irr (l : List (CohnGen m n)) : Prop := l.IsChain fun g h => ¬ Bad g h

theorem irr_nil : Irr ([] : List (CohnGen m n)) := List.isChain_nil

theorem Irr.tail {g : CohnGen m n} {l : List (CohnGen m n)} (h : Irr (g :: l)) : Irr l :=
  List.IsChain.tail h

theorem irr_cons {g : CohnGen m n} {l : List (CohnGen m n)} (hl : Irr l)
    (hg : ∀ h ∈ l.head?, ¬ Bad g h) : Irr (g :: l) :=
  List.isChain_cons.2 ⟨hg, hl⟩

theorem irr_singleton (g : CohnGen m n) : Irr [g] := irr_cons irr_nil (by simp)

theorem head_ok {g : CohnGen m n} {l : List (CohnGen m n)} (h : Irr (g :: l)) :
    ∀ h' ∈ l.head?, ¬ Bad g h' := (List.isChain_cons.1 h).1

/-- `Irr (g :: l)` does not see the *first* index of `g`: the `a`-case. -/
theorem irr_cons_inl_congr {i i' : Fin m} {v : Fin n} {l : List (CohnGen m n)}
    (h : Irr (Sum.inl (i, v) :: l)) : Irr (Sum.inl (i', v) :: l) := by
  refine irr_cons h.tail fun h' hh' => ?_
  have := head_ok h h' hh'
  revert this
  rcases h' with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]

/-- `Irr (g :: l)` does not see the *first* index of `g`: the `b`-case. -/
theorem irr_cons_inr_congr {v v' : Fin n} {k : Fin m} {l : List (CohnGen m n)}
    (h : Irr (Sum.inr (v, k) :: l)) : Irr (Sum.inr (v', k) :: l) := by
  refine irr_cons h.tail fun h' hh' => ?_
  have := head_ok h h' hh'
  revert this
  rcases h' with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]

/-! ### The free module on all words, and the action of a generator -/

/-- The free `ℤ`-module on **all** words in the generators.  The representation below only ever
acts on the submodule `Nsub` spanned by the irreducible ones; that restriction is essential,
because the relations `AB = I`, `BA = I` fail on a reducible basis word. -/
abbrev Mod (m n : ℕ) : Type := List (CohnGen m n) →₀ ℤ

/-- The indices `v ≠ 1` over which Cohn's reduction moves (8), (9) sum. -/
def pos (N : ℕ) : Finset (Fin N) := {v : Fin N | (v : ℕ) ≠ 0}

@[simp] theorem mem_pos {N : ℕ} {v : Fin N} : v ∈ pos N ↔ (v : ℕ) ≠ 0 := by simp [pos]

/-- **Left multiplication by a generator, in normal form.**  Prepending `g` to an irreducible
word `l` is again irreducible unless `g` and the first letter of `l` form a forbidden factor, in
which case Cohn's move (8) `a_{i1}b_{1k} ↦ δ_{ik} - ∑_{v ≠ 1} a_{iv}b_{vk}` or (9)
`b_{h1}a_{1j} ↦ δ_{hj} - ∑_{μ ≠ 1} b_{hμ}a_{μj}` applies.  Neither move creates a new forbidden
factor, so no recursion is needed. -/
noncomputable def actw : CohnGen m n → List (CohnGen m n) → Mod m n
  | g, [] => Finsupp.single [g] 1
  | Sum.inl (i, v), Sum.inr (w, l) :: t =>
      if (v : ℕ) = 0 ∧ (w : ℕ) = 0 then
        (if i = l then Finsupp.single t 1 else 0) -
          ∑ v' ∈ pos n, Finsupp.single (Sum.inl (i, v') :: Sum.inr (v', l) :: t) 1
      else Finsupp.single (Sum.inl (i, v) :: Sum.inr (w, l) :: t) 1
  | Sum.inr (v, i), Sum.inl (j, w) :: t =>
      if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
        (if v = w then Finsupp.single t 1 else 0) -
          ∑ i' ∈ pos m, Finsupp.single (Sum.inr (v, i') :: Sum.inl (i', w) :: t) 1
      else Finsupp.single (Sum.inr (v, i) :: Sum.inl (j, w) :: t) 1
  | Sum.inl (i, v), Sum.inl (j, w) :: t =>
      Finsupp.single (Sum.inl (i, v) :: Sum.inl (j, w) :: t) 1
  | Sum.inr (v, i), Sum.inr (w, j) :: t =>
      Finsupp.single (Sum.inr (v, i) :: Sum.inr (w, j) :: t) 1

/-- The action of a generator on `Mod m n`. -/
noncomputable def op (g : CohnGen m n) : Mod m n →ₗ[ℤ] Mod m n :=
  Finsupp.linearCombination ℤ (actw g)

@[simp] theorem op_single (g : CohnGen m n) (l : List (CohnGen m n)) (c : ℤ) :
    op g (Finsupp.single l c) = c • actw g l := by
  rw [op, Finsupp.linearCombination_single]

/-- The prepending case: no forbidden factor is created. -/
theorem actw_of_not_bad (g : CohnGen m n) (l : List (CohnGen m n))
    (h : ∀ h' ∈ l.head?, ¬ Bad g h') : actw g l = Finsupp.single (g :: l) 1 := by
  match g, l with
  | g, [] => rfl
  | Sum.inl (i, v), Sum.inr (w, l) :: t =>
      have : ¬ ((v : ℕ) = 0 ∧ (w : ℕ) = 0) := by simpa [Bad] using h _ rfl
      simp [actw, this]
  | Sum.inr (v, i), Sum.inl (j, w) :: t =>
      have : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) := by simpa [Bad] using h _ rfl
      simp [actw, this]
  | Sum.inl (i, v), Sum.inl (j, w) :: t => rfl
  | Sum.inr (v, i), Sum.inr (w, j) :: t => rfl

theorem actw_inl_bad (i : Fin m) (v : Fin n) (w : Fin n) (l : Fin m)
    (t : List (CohnGen m n)) (hv : (v : ℕ) = 0) (hw : (w : ℕ) = 0) :
    actw (Sum.inl (i, v)) (Sum.inr (w, l) :: t) =
      (if i = l then Finsupp.single t 1 else 0) -
        ∑ v' ∈ pos n, Finsupp.single (Sum.inl (i, v') :: Sum.inr (v', l) :: t) 1 := by
  simp [actw, hv, hw]

theorem actw_inr_bad (v : Fin n) (i : Fin m) (j : Fin m) (w : Fin n)
    (t : List (CohnGen m n)) (hi : (i : ℕ) = 0) (hj : (j : ℕ) = 0) :
    actw (Sum.inr (v, i)) (Sum.inl (j, w) :: t) =
      (if v = w then Finsupp.single t 1 else 0) -
        ∑ i' ∈ pos m, Finsupp.single (Sum.inr (v, i') :: Sum.inl (i', w) :: t) 1 := by
  simp [actw, hi, hj]

/-! ### The two defining relations, on the irreducible words -/

theorem sum_univ_split {N : ℕ} (hN : 0 < N) {A : Type*} [AddCommMonoid A] (f : Fin N → A) :
    ∑ v : Fin N, f v = f ⟨0, hN⟩ + ∑ v ∈ pos N, f v := by
  have h1 : (Finset.univ : Finset (Fin N)) = insert (⟨0, hN⟩ : Fin N) (pos N) := by
    ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, mem_pos]
    by_cases h : (v : ℕ) = 0
    · exact Or.inl (Fin.ext h)
    · exact Or.inr h
  have h2 : (⟨0, hN⟩ : Fin N) ∉ pos N := by simp
  rw [h1, Finset.sum_insert h2]

/-- **The workhorse for `AB = I`.**  Note that this needs no irreducibility hypothesis on `u`:
the reduction move only looks at the two letters at the junction. -/
theorem sum_actw_inl_inr (hn : 0 < n) (i k : Fin m) (u : List (CohnGen m n)) :
    ∑ v : Fin n, actw (Sum.inl (i, v)) (Sum.inr (v, k) :: u)
      = if i = k then Finsupp.single u 1 else 0 := by
  rw [sum_univ_split hn]
  have hz : actw (Sum.inl (i, (⟨0, hn⟩ : Fin n))) (Sum.inr ((⟨0, hn⟩ : Fin n), k) :: u)
      = (if i = k then Finsupp.single u 1 else 0) -
        ∑ v' ∈ pos n, Finsupp.single (Sum.inl (i, v') :: Sum.inr (v', k) :: u) 1 :=
    actw_inl_bad i _ _ k u rfl rfl
  have hp : ∀ v ∈ pos n, actw (Sum.inl (i, v)) (Sum.inr (v, k) :: u)
      = Finsupp.single (Sum.inl (i, v) :: Sum.inr (v, k) :: u) 1 := by
    intro v hv
    refine actw_of_not_bad _ _ fun h' hh' => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
    subst hh'
    simp [Bad, mem_pos.1 hv]
  rw [hz, Finset.sum_congr rfl hp]
  abel

/-- **The workhorse for `BA = I`.** -/
theorem sum_actw_inr_inl (hm : 0 < m) (v w : Fin n) (u : List (CohnGen m n)) :
    ∑ i : Fin m, actw (Sum.inr (v, i)) (Sum.inl (i, w) :: u)
      = if v = w then Finsupp.single u 1 else 0 := by
  rw [sum_univ_split hm]
  have hz : actw (Sum.inr (v, (⟨0, hm⟩ : Fin m))) (Sum.inl ((⟨0, hm⟩ : Fin m), w) :: u)
      = (if v = w then Finsupp.single u 1 else 0) -
        ∑ i' ∈ pos m, Finsupp.single (Sum.inr (v, i') :: Sum.inl (i', w) :: u) 1 :=
    actw_inr_bad v _ _ w u rfl rfl
  have hp : ∀ i ∈ pos m, actw (Sum.inr (v, i)) (Sum.inl (i, w) :: u)
      = Finsupp.single (Sum.inr (v, i) :: Sum.inl (i, w) :: u) 1 := by
    intro i hi
    refine actw_of_not_bad _ _ fun h' hh' => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
    subst hh'
    simp [Bad, mem_pos.1 hi]
  rw [hz, Finset.sum_congr rfl hp]
  abel


/-- The `AB = I` relation, on an irreducible basis word whose head starts no forbidden factor
with a `b`. -/
theorem opAB_single_ok (hn : 0 < n) (i k : Fin m) (l : List (CohnGen m n))
    (hok : ∀ v : Fin n, ∀ h ∈ l.head?, ¬ Bad (Sum.inr (v, k)) h) :
    ∑ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (Finsupp.single l 1))
      = (if i = k then Finsupp.single l 1 else 0) := by
  have hrw : ∀ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (Finsupp.single l 1))
      = actw (Sum.inl (i, v)) (Sum.inr (v, k) :: l) := by
    intro v
    rw [op_single, one_smul, actw_of_not_bad _ _ (hok v), op_single, one_smul]
  simp_rw [hrw]
  exact sum_actw_inl_inr hn i k l

/-- The `AB = I` relation, on an irreducible basis word beginning with `a_{1w}` (the case where
Cohn's move (9) fires first). -/
theorem opAB_single_bad (hn : 0 < n) (i k : Fin m) (w : Fin n) (t : List (CohnGen m n))
    (hk : (k : ℕ) = 0) (ht : ∀ h ∈ t.head?, ¬ Bad (Sum.inl (k, w)) h) :
    ∑ v : Fin n,
        op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (Finsupp.single (Sum.inl (k, w) :: t) 1))
      = (if i = k then Finsupp.single (Sum.inl (k, w) :: t) 1 else 0) := by
  have hstep : ∀ v : Fin n,
      op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (Finsupp.single (Sum.inl (k, w) :: t) 1))
        = (if v = w then actw (Sum.inl (i, v)) t else 0) -
          ∑ i' ∈ pos m, actw (Sum.inl (i, v)) (Sum.inr (v, i') :: Sum.inl (i', w) :: t) := by
    intro v
    rw [op_single, one_smul, actw_inr_bad v k k w t hk hk, map_sub]
    congr 1
    · split_ifs with h
      · rw [op_single, one_smul]
      · rw [map_zero]
    · rw [map_sum]
      exact Finset.sum_congr rfl fun i' _ => by rw [op_single, one_smul]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ v : Fin n, (if v = w then actw (Sum.inl (i, v)) t else 0)
      = actw (Sum.inl (i, w)) t := by
    rw [Finset.sum_ite_eq' Finset.univ w fun v => actw (Sum.inl (i, v)) t]
    simp
  have h2 : ∑ v : Fin n, ∑ i' ∈ pos m,
        actw (Sum.inl (i, v)) (Sum.inr (v, i') :: Sum.inl (i', w) :: t)
      = ∑ i' ∈ pos m, (if i = i' then Finsupp.single (Sum.inl (i', w) :: t) 1 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => sum_actw_inl_inr hn i i' _
  have h4 : actw (Sum.inl (i, w)) t = Finsupp.single (Sum.inl (i, w) :: t) 1 := by
    refine actw_of_not_bad _ _ fun h' hh' => ?_
    have hb := ht h' hh'
    revert hb
    rcases h' with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]
  rw [h1, h2, h4, Finset.sum_ite_eq]
  by_cases hi : (i : ℕ) = 0
  · have hik : i = k := Fin.ext (hi.trans hk.symm)
    simp [hik, hk]
  · have hik : i ≠ k := fun h => hi (by rw [h, hk])
    simp [hik, hi]

/-- **Cohn's relation `AB = I_m`**, verified on the irreducible words. -/
theorem opAB_single (hn : 0 < n) (i k : Fin m) (l : List (CohnGen m n)) (hl : Irr l) :
    ∑ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (Finsupp.single l 1))
      = (if i = k then Finsupp.single l 1 else 0) := by
  rcases l with _ | ⟨g, t⟩
  · exact opAB_single_ok hn i k [] (by simp)
  rcases g with ⟨j, w⟩ | ⟨x, y⟩
  · by_cases hk : (k : ℕ) = 0
    · by_cases hj : (j : ℕ) = 0
      · have hjk : j = k := Fin.ext (hj.trans hk.symm)
        subst hjk
        exact opAB_single_bad hn i j w t hj (head_ok hl)
      · refine opAB_single_ok hn i k _ fun v h' hh' => ?_
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
        subst hh'
        simp [Bad, hj]
    · refine opAB_single_ok hn i k _ fun v h' hh' => ?_
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
      subst hh'
      simp [Bad, hk]
  · refine opAB_single_ok hn i k _ fun v h' hh' => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
    subst hh'
    simp [Bad]


/-- The `BA = I` relation, on an irreducible basis word whose head starts no forbidden factor
with an `a`. -/
theorem opBA_single_ok (hm : 0 < m) (v w : Fin n) (l : List (CohnGen m n))
    (hok : ∀ i : Fin m, ∀ h ∈ l.head?, ¬ Bad (Sum.inl (i, w)) h) :
    ∑ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (Finsupp.single l 1))
      = (if v = w then Finsupp.single l 1 else 0) := by
  have hrw : ∀ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (Finsupp.single l 1))
      = actw (Sum.inr (v, i)) (Sum.inl (i, w) :: l) := by
    intro i
    rw [op_single, one_smul, actw_of_not_bad _ _ (hok i), op_single, one_smul]
  simp_rw [hrw]
  exact sum_actw_inr_inl hm v w l

/-- The `BA = I` relation, on an irreducible basis word beginning with `b_{1y}`. -/
theorem opBA_single_bad (hm : 0 < m) (v w : Fin n) (y : Fin m) (t : List (CohnGen m n))
    (hw : (w : ℕ) = 0) (ht : ∀ h ∈ t.head?, ¬ Bad (Sum.inr (w, y)) h) :
    ∑ i : Fin m,
        op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (Finsupp.single (Sum.inr (w, y) :: t) 1))
      = (if v = w then Finsupp.single (Sum.inr (w, y) :: t) 1 else 0) := by
  have hstep : ∀ i : Fin m,
      op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (Finsupp.single (Sum.inr (w, y) :: t) 1))
        = (if i = y then actw (Sum.inr (v, i)) t else 0) -
          ∑ v' ∈ pos n, actw (Sum.inr (v, i)) (Sum.inl (i, v') :: Sum.inr (v', y) :: t) := by
    intro i
    rw [op_single, one_smul, actw_inl_bad i w w y t hw hw, map_sub]
    congr 1
    · split_ifs with h
      · rw [op_single, one_smul]
      · rw [map_zero]
    · rw [map_sum]
      exact Finset.sum_congr rfl fun v' _ => by rw [op_single, one_smul]
  simp_rw [hstep]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin m, (if i = y then actw (Sum.inr (v, i)) t else 0)
      = actw (Sum.inr (v, y)) t := by
    rw [Finset.sum_ite_eq' Finset.univ y fun i => actw (Sum.inr (v, i)) t]
    simp
  have h2 : ∑ i : Fin m, ∑ v' ∈ pos n,
        actw (Sum.inr (v, i)) (Sum.inl (i, v') :: Sum.inr (v', y) :: t)
      = ∑ v' ∈ pos n, (if v = v' then Finsupp.single (Sum.inr (v', y) :: t) 1 else 0) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v' _ => sum_actw_inr_inl hm v v' _
  have h4 : actw (Sum.inr (v, y)) t = Finsupp.single (Sum.inr (v, y) :: t) 1 := by
    refine actw_of_not_bad _ _ fun h' hh' => ?_
    have hb := ht h' hh'
    revert hb
    rcases h' with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]
  rw [h1, h2, h4, Finset.sum_ite_eq]
  by_cases hv : (v : ℕ) = 0
  · have hvw : v = w := Fin.ext (hv.trans hw.symm)
    simp [hvw, hw]
  · have hvw : v ≠ w := fun h => hv (by rw [h, hw])
    simp [hvw, hv]

/-- **Cohn's relation `BA = I_n`**, verified on the irreducible words. -/
theorem opBA_single (hm : 0 < m) (v w : Fin n) (l : List (CohnGen m n)) (hl : Irr l) :
    ∑ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (Finsupp.single l 1))
      = (if v = w then Finsupp.single l 1 else 0) := by
  rcases l with _ | ⟨g, t⟩
  · exact opBA_single_ok hm v w [] (by simp)
  rcases g with ⟨j, z⟩ | ⟨x, y⟩
  · refine opBA_single_ok hm v w _ fun i h' hh' => ?_
    simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
    subst hh'
    simp [Bad]
  · by_cases hw : (w : ℕ) = 0
    · by_cases hx : (x : ℕ) = 0
      · have hxw : x = w := Fin.ext (hx.trans hw.symm)
        subst hxw
        exact opBA_single_bad hm v x y t hx (head_ok hl)
      · refine opBA_single_ok hm v w _ fun i h' hh' => ?_
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
        subst hh'
        simp [Bad, hx]
    · refine opBA_single_ok hm v w _ fun i h' hh' => ?_
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
      subst hh'
      simp [Bad, hw]


/-! ### Passing to the submodule spanned by the irreducible words -/

/-- The submodule of `Mod m n` spanned by the irreducible words. -/
noncomputable def Nsub (m n : ℕ) : Submodule ℤ (Mod m n) :=
  Finsupp.supported ℤ ℤ {l : List (CohnGen m n) | Irr l}

theorem single_mem_Nsub {l : List (CohnGen m n)} (h : Irr l) (c : ℤ) :
    Finsupp.single l c ∈ Nsub m n := Finsupp.single_mem_supported ℤ c h

theorem irr_of_mem_Nsub {t : Mod m n} (ht : t ∈ Nsub m n) {l : List (CohnGen m n)}
    (hl : l ∈ t.support) : Irr l := (Finsupp.mem_supported ℤ t).1 ht hl

theorem mapsTo_Nsub (L : Mod m n →ₗ[ℤ] Mod m n)
    (h : ∀ l : List (CohnGen m n), Irr l → L (Finsupp.single l 1) ∈ Nsub m n) :
    ∀ t ∈ Nsub m n, L t ∈ Nsub m n := by
  intro t ht
  rw [Nsub, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨l, hl, rfl⟩ := hy; exact h l hl
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

theorem actw_mem_Nsub (g : CohnGen m n) {l : List (CohnGen m n)} (hl : Irr l) :
    actw g l ∈ Nsub m n := by
  rcases l with _ | ⟨h, t⟩
  · rw [actw_of_not_bad g [] (by simp)]
    exact single_mem_Nsub (irr_cons hl (by simp)) 1
  by_cases hbad : Bad g h
  · rcases g with ⟨i, v⟩ | ⟨v, i⟩ <;> rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact absurd hbad (by simp [Bad])
    · obtain ⟨hv, hx⟩ : (v : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      rw [actw_inl_bad i v x y t hv hx]
      refine sub_mem ?_ (sum_mem fun v' hv' => ?_)
      · split_ifs
        · exact single_mem_Nsub hl.tail 1
        · exact zero_mem _
      · refine single_mem_Nsub (irr_cons (irr_cons_inr_congr hl) fun h' hh' => ?_) 1
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
        subst hh'
        simp [Bad, mem_pos.1 hv']
    · obtain ⟨hi, hx⟩ : (i : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      rw [actw_inr_bad v i x y t hi hx]
      refine sub_mem ?_ (sum_mem fun i' hi' => ?_)
      · split_ifs
        · exact single_mem_Nsub hl.tail 1
        · exact zero_mem _
      · refine single_mem_Nsub (irr_cons (irr_cons_inl_congr hl) fun h' hh' => ?_) 1
        simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
        subst hh'
        simp [Bad, mem_pos.1 hi']
    · exact absurd hbad (by simp [Bad])
  · have hok : ∀ h' ∈ (h :: t).head?, ¬ Bad g h' := by
      intro h' hh'
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
      exact hh' ▸ hbad
    rw [actw_of_not_bad g _ hok]
    exact single_mem_Nsub (irr_cons hl hok) 1

theorem op_mapsTo (g : CohnGen m n) : ∀ t ∈ Nsub m n, op g t ∈ Nsub m n :=
  mapsTo_Nsub (op g) fun l hl => by
    rw [op_single, one_smul]; exact actw_mem_Nsub g hl

theorem opAB_mem (hn : 0 < n) (i k : Fin m) : ∀ t ∈ Nsub m n,
    ∑ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) t) = if i = k then t else 0 := by
  intro t ht
  rw [Nsub, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨l, hl, rfl⟩ := hy; exact opAB_single hn i k l hl
  | zero => simp
  | add y z _ _ hy hz =>
      have hd : ∀ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (y + z))
          = op (Sum.inl (i, v)) (op (Sum.inr (v, k)) y)
            + op (Sum.inl (i, v)) (op (Sum.inr (v, k)) z) := fun v => by rw [map_add, map_add]
      simp_rw [hd]
      rw [Finset.sum_add_distrib, hy, hz]
      split_ifs <;> simp
  | smul c y _ hy =>
      have hd : ∀ v : Fin n, op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (c • y))
          = c • op (Sum.inl (i, v)) (op (Sum.inr (v, k)) y) := fun v => by rw [map_smul, map_smul]
      simp_rw [hd]
      rw [← Finset.smul_sum, hy]
      split_ifs <;> simp

theorem opBA_mem (hm : 0 < m) (v w : Fin n) : ∀ t ∈ Nsub m n,
    ∑ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) t) = if v = w then t else 0 := by
  intro t ht
  rw [Nsub, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨l, hl, rfl⟩ := hy; exact opBA_single hm v w l hl
  | zero => simp
  | add y z _ _ hy hz =>
      have hd : ∀ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (y + z))
          = op (Sum.inr (v, i)) (op (Sum.inl (i, w)) y)
            + op (Sum.inr (v, i)) (op (Sum.inl (i, w)) z) := fun i => by rw [map_add, map_add]
      simp_rw [hd]
      rw [Finset.sum_add_distrib, hy, hz]
      split_ifs <;> simp
  | smul c y _ hy =>
      have hd : ∀ i : Fin m, op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (c • y))
          = c • op (Sum.inr (v, i)) (op (Sum.inl (i, w)) y) := fun i => by rw [map_smul, map_smul]
      simp_rw [hd]
      rw [← Finset.smul_sum, hy]
      split_ifs <;> simp


/-! ### The representation of the free algebra -/

/-- The action of a generator on the span of the irreducible words. -/
noncomputable def opN (g : CohnGen m n) : Module.End ℤ ↥(Nsub m n) :=
  LinearMap.restrict (op g) (op_mapsTo g)

@[simp] theorem opN_coe (g : CohnGen m n) (x : ↥(Nsub m n)) :
    ((opN g x : ↥(Nsub m n)) : Mod m n) = op g (x : Mod m n) := rfl

theorem opN_AB (hn : 0 < n) (i k : Fin m) :
    ∑ v : Fin n, opN (Sum.inl (i, v)) * opN (Sum.inr (v, k))
      = if i = k then (1 : Module.End ℤ ↥(Nsub m n)) else 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  have hL : ∀ v : Fin n,
      (((opN (Sum.inl (i, v)) * opN (Sum.inr (v, k))) x : ↥(Nsub m n)) : Mod m n)
        = op (Sum.inl (i, v)) (op (Sum.inr (v, k)) (x : Mod m n)) := fun _ => rfl
  simp_rw [hL]
  rw [opAB_mem hn i k (x : Mod m n) x.property]
  split_ifs <;> simp

theorem opN_BA (hm : 0 < m) (v w : Fin n) :
    ∑ i : Fin m, opN (Sum.inr (v, i)) * opN (Sum.inl (i, w))
      = if v = w then (1 : Module.End ℤ ↥(Nsub m n)) else 0 := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.sum_apply, Submodule.coe_sum]
  have hL : ∀ i : Fin m,
      (((opN (Sum.inr (v, i)) * opN (Sum.inl (i, w))) x : ↥(Nsub m n)) : Mod m n)
        = op (Sum.inr (v, i)) (op (Sum.inl (i, w)) (x : Mod m n)) := fun _ => rfl
  simp_rw [hL]
  rw [opBA_mem hm v w (x : Mod m n) x.property]
  split_ifs <;> simp

/-- **The representation of `ℤ⟨a, b⟩` on the free module over the irreducible words.**  It
satisfies the two matrix relations (`rho_AB`, `rho_BA`), hence factors through any presentation
of `V_{m,n}`. -/
noncomputable def rho (m n : ℕ) : CohnFree m n →ₐ[ℤ] Module.End ℤ ↥(Nsub m n) :=
  FreeAlgebra.lift ℤ opN

@[simp] theorem rho_ι (g : CohnGen m n) : rho m n (FreeAlgebra.ι ℤ g) = opN g := by
  simp [rho]

theorem rho_AB (hn : 0 < n) (i k : Fin m) :
    ∑ v : Fin n, rho m n (cohnA i v) * rho m n (cohnB v k)
      = if i = k then (1 : Module.End ℤ ↥(Nsub m n)) else 0 := by
  simpa [cohnA, cohnB] using opN_AB (m := m) (n := n) hn i k

theorem rho_BA (hm : 0 < m) (v w : Fin n) :
    ∑ i : Fin m, rho m n (cohnB v i) * rho m n (cohnA i w)
      = if v = w then (1 : Module.End ℤ ↥(Nsub m n)) else 0 := by
  simpa [cohnA, cohnB] using opN_BA (m := m) (n := n) hm v w


/-! ### The length grading on `Mod m n`

The associated-graded bookkeeping for Cohn's length filtration: `mdeg t` is the greatest length
of a word in the support of `t`, i.e. the degree of the normal form `t`. -/

/-- The greatest length of a word in the support of `t`: the degree of the normal form `t`. -/
noncomputable def mdeg (t : Mod m n) : WithBot ℕ := t.support.sup fun l => (l.length : WithBot ℕ)

theorem mdeg_def (t : Mod m n) : mdeg t = t.support.sup fun l => (l.length : WithBot ℕ) := rfl

theorem le_mdeg {t : Mod m n} {l : List (CohnGen m n)} (hl : l ∈ t.support) :
    (l.length : WithBot ℕ) ≤ mdeg t :=
  Finset.le_sup (f := fun l : List (CohnGen m n) => (l.length : WithBot ℕ)) hl

theorem mdeg_le_iff {t : Mod m n} {d : ℕ} :
    mdeg t ≤ (d : WithBot ℕ) ↔ ∀ l ∈ t.support, l.length ≤ d := by
  simp [mdeg, Finset.sup_le_iff, Nat.cast_le]

theorem mdeg_le {t : Mod m n} {d : ℕ} (h : ∀ l ∈ t.support, l.length ≤ d) :
    mdeg t ≤ (d : WithBot ℕ) := mdeg_le_iff.2 h

/-- A word longer than the degree of `t` does not occur in `t`. -/
theorem eq_zero_of_mdeg_lt {t : Mod m n} {l : List (CohnGen m n)}
    (h : mdeg t < (l.length : WithBot ℕ)) : t l = 0 := by
  by_contra hne
  exact absurd (le_mdeg (Finsupp.mem_support_iff.2 hne)) (not_le.2 h)

@[simp] theorem mdeg_zero : mdeg (0 : Mod m n) = ⊥ := by simp [mdeg]

theorem mdeg_mono {t s : Mod m n} (h : t.support ⊆ s.support) : mdeg t ≤ mdeg s :=
  Finset.sup_mono h

theorem mdeg_eq_bot_iff {t : Mod m n} : mdeg t = ⊥ ↔ t = 0 := by
  rw [mdeg, Finset.sup_eq_bot_iff]
  refine ⟨fun h => ?_, fun h => by rw [h]; simp⟩
  rw [← Finsupp.support_eq_empty]
  by_contra hne
  obtain ⟨l, hl⟩ := Finset.nonempty_of_ne_empty hne
  exact absurd (h l hl) (by simp)

theorem mdeg_single_le (l : List (CohnGen m n)) (c : ℤ) :
    mdeg (Finsupp.single l c) ≤ (l.length : WithBot ℕ) :=
  mdeg_le fun l' hl' => by
    have := Finsupp.support_single_subset hl'
    simp only [Finset.mem_singleton] at this
    simp [this]

theorem mdeg_single (l : List (CohnGen m n)) {c : ℤ} (hc : c ≠ 0) :
    mdeg (Finsupp.single l c) = (l.length : WithBot ℕ) := by
  rw [mdeg, show (Finsupp.single l c).support = {l} from Finsupp.support_single _ hc]
  simp

theorem mdeg_add_le (t s : Mod m n) : mdeg (t + s) ≤ max (mdeg t) (mdeg s) := by
  rw [mdeg_def]
  refine Finset.sup_le fun l hl => ?_
  rcases Finset.mem_union.1 (Finsupp.support_add hl) with h | h
  · exact le_trans (le_mdeg h) (le_max_left _ _)
  · exact le_trans (le_mdeg h) (le_max_right _ _)

theorem mdeg_neg (t : Mod m n) : mdeg (-t) = mdeg t := by
  rw [mdeg_def, mdeg_def, Finsupp.support_neg]

theorem mdeg_sub_le (t s : Mod m n) : mdeg (t - s) ≤ max (mdeg t) (mdeg s) := by
  rw [sub_eq_add_neg]; simpa [mdeg_neg] using mdeg_add_le t (-s)

theorem mdeg_smul_le (c : ℤ) (t : Mod m n) : mdeg (c • t) ≤ mdeg t :=
  mdeg_mono Finsupp.support_smul

theorem mdeg_smul {c : ℤ} (hc : c ≠ 0) (t : Mod m n) : mdeg (c • t) = mdeg t := by
  rw [mdeg_def, mdeg_def, Finsupp.support_smul_eq hc]

theorem mdeg_sum_le {ι : Type*} (s : Finset ι) (f : ι → Mod m n) :
    mdeg (∑ i ∈ s, f i) ≤ s.sup fun i => mdeg (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [mdeg]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sup_insert]
      exact le_trans (mdeg_add_le _ _) (max_le_max le_rfl ih)

/-! ### Left multiplication by a word, and the degree bound -/

theorem mdeg_actw_le (g : CohnGen m n) (l : List (CohnGen m n)) :
    mdeg (actw g l) ≤ ((l.length + 1 : ℕ) : WithBot ℕ) := by
  rcases l with _ | ⟨h, t⟩
  · rw [actw_of_not_bad g [] (by simp)]
    simpa using mdeg_single_le [g] 1
  by_cases hbad : Bad g h
  · rcases g with ⟨i, v⟩ | ⟨v, i⟩ <;> rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact absurd hbad (by simp [Bad])
    · obtain ⟨hv, hx⟩ : (v : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      rw [actw_inl_bad i v x y t hv hx]
      refine le_trans (mdeg_sub_le _ _) (max_le ?_ ?_)
      · split_ifs
        · exact le_trans (mdeg_single_le _ _) (by exact_mod_cast Nat.le_add_right t.length 2)
        · simp [mdeg]
      · refine le_trans (mdeg_sum_le _ _) (Finset.sup_le fun v' _ => ?_)
        exact le_trans (mdeg_single_le _ _) (by simp)
    · obtain ⟨hi, hx⟩ : (i : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      rw [actw_inr_bad v i x y t hi hx]
      refine le_trans (mdeg_sub_le _ _) (max_le ?_ ?_)
      · split_ifs
        · exact le_trans (mdeg_single_le _ _) (by exact_mod_cast Nat.le_add_right t.length 2)
        · simp [mdeg]
      · refine le_trans (mdeg_sum_le _ _) (Finset.sup_le fun i' _ => ?_)
        exact le_trans (mdeg_single_le _ _) (by simp)
    · exact absurd hbad (by simp [Bad])
  · have hok : ∀ h' ∈ (h :: t).head?, ¬ Bad g h' := by
      intro h' hh'
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
      exact hh' ▸ hbad
    rw [actw_of_not_bad g _ hok]
    exact le_trans (mdeg_single_le _ _) (by simp)

theorem mdeg_op_le {t : Mod m n} {d : ℕ} (g : CohnGen m n) (h : mdeg t ≤ (d : WithBot ℕ)) :
    mdeg (op g t) ≤ ((d + 1 : ℕ) : WithBot ℕ) := by
  rw [op, Finsupp.linearCombination_apply, Finsupp.sum]
  refine le_trans (mdeg_sum_le _ _) (Finset.sup_le fun l hl => ?_)
  refine le_trans (mdeg_smul_le _ _) (le_trans (mdeg_actw_le g l) ?_)
  exact_mod_cast Nat.add_le_add_right (mdeg_le_iff.1 h l hl) 1

/-- **Left multiplication by a whole word** on `Mod m n`. -/
noncomputable def opw : List (CohnGen m n) → Mod m n →ₗ[ℤ] Mod m n
  | [] => LinearMap.id
  | g :: l => (op g).comp (opw l)

@[simp] theorem opw_nil (t : Mod m n) : opw [] t = t := rfl

@[simp] theorem opw_cons (g : CohnGen m n) (l : List (CohnGen m n)) (t : Mod m n) :
    opw (g :: l) t = op g (opw l t) := rfl

theorem opw_append (l l' : List (CohnGen m n)) (t : Mod m n) :
    opw (l ++ l') t = opw l (opw l' t) := by
  induction l with
  | nil => rfl
  | cons g l ih => rw [List.cons_append, opw_cons, ih, opw_cons]

theorem mdeg_opw_le {t : Mod m n} {d : ℕ} (l : List (CohnGen m n))
    (h : mdeg t ≤ (d : WithBot ℕ)) : mdeg (opw l t) ≤ ((l.length + d : ℕ) : WithBot ℕ) := by
  induction l with
  | nil => simpa using h
  | cons g l ih =>
      rw [opw_cons]
      refine le_trans (mdeg_op_le g ih) (le_of_eq ?_)
      norm_cast
      simp
      omega

/-- **Multiplication of normal forms is concatenation** when no forbidden factor is created.
This is the analogue of `DartLean.R_112.repV_mon_single`. -/
theorem opw_single_of_irr {l w : List (CohnGen m n)} (h : Irr (l ++ w)) (c : ℤ) :
    opw l (Finsupp.single w c) = Finsupp.single (l ++ w) c := by
  induction l with
  | nil => simp
  | cons g l ih =>
      rw [List.cons_append] at h
      rw [opw_cons, ih h.tail, op_single, actw_of_not_bad _ _ (head_ok h), List.cons_append,
        Finsupp.smul_single, smul_eq_mul, mul_one]

/-! ### Junction lemmas -/

/-- `Bad x h` does not see the *second* index of an `a`-letter `h`. -/
theorem bad_inl_right (x : CohnGen m n) (i : Fin m) (v v' : Fin n) :
    Bad x (Sum.inl (i, v)) ↔ Bad x (Sum.inl (i, v')) := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]

/-- `Bad x h` does not see the *second* index of a `b`-letter `h`. -/
theorem bad_inr_right (x : CohnGen m n) (w : Fin n) (k k' : Fin m) :
    Bad x (Sum.inr (w, k)) ↔ Bad x (Sum.inr (w, k')) := by
  rcases x with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Bad]

theorem irr_append_iff {l u : List (CohnGen m n)} :
    Irr (l ++ u) ↔ Irr l ∧ Irr u ∧ ∀ g ∈ l.getLast?, ∀ h ∈ u.head?, ¬ Bad g h :=
  List.isChain_append

theorem append_cons₂_eq_iff {α : Type*} {L W U U' : List α} {a b a' b' : α}
    (hlen : W.length = L.length) :
    (L ++ a :: b :: U = W ++ a' :: b' :: U') ↔ (W = L ∧ a' = a ∧ b' = b ∧ U' = U) := by
  constructor
  · intro hh
    obtain ⟨h1, h2⟩ := List.append_inj hh hlen.symm
    subst h1
    simp only [List.cons.injEq] at h2
    exact ⟨rfl, h2.1.symm, h2.2.1.symm, h2.2.2.symm⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- **The leading coefficient of a product of two normal-form words.**

Applying `opw (L ++ [g])` to an irreducible word `h :: U` produces, in the top degree
`|L| + |U| + 2`, exactly the words `L ++ g' :: h' :: U` weighted by the coefficient of
`[g', h']` in `actw g [h]`: Cohn's reduction moves only ever touch the two letters at the
junction, and they change only the second index of the left one and the first index of the
right one — precisely the indices the outer junctions do not look at.  This is the
multiplication of the associated graded ring `ℤ⟨a, b⟩/(AB, BA)`, computed on basis words. -/
theorem opw_top_coeff {L U W U' : List (CohnGen m n)} {g h g' h' : CohnGen m n}
    (hL : Irr (L ++ [g])) (hU : Irr (h :: U))
    (hW : W.length = L.length) (hU' : U'.length = U.length) :
    (opw (L ++ [g]) (Finsupp.single (h :: U) 1)) (W ++ g' :: h' :: U')
      = (if W = L ∧ U' = U then (actw g [h]) [g', h'] else 0) := by
  classical
  have hIrrL : Irr L := (irr_append_iff.1 hL).1
  have hjunc : ∀ x ∈ L.getLast?, ¬ Bad x g := fun x hx =>
    (irr_append_iff.1 hL).2.2 x hx g (by simp)
  have hlen : (W ++ g' :: h' :: U').length = L.length + U.length + 2 := by
    simp only [List.length_append, List.length_cons, hW, hU']; omega
  have hstep : opw (L ++ [g]) (Finsupp.single (h :: U) 1) = opw L (actw g (h :: U)) := by
    rw [opw_append, opw_cons, opw_nil, op_single, one_smul]
  rw [hstep]
  by_cases hbad : Bad g h
  · rcases g with ⟨i, v⟩ | ⟨v, i⟩ <;> rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact absurd hbad (by simp [Bad])
    · -- Cohn's move (8): `a_{i0} b_{0y} ↦ δ_{iy} - ∑_{v' ≠ 0} a_{iv'} b_{v'y}`.
      obtain ⟨hv, hx⟩ : (v : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      have hlow : (opw L (if i = y then Finsupp.single U 1 else 0))
          (W ++ g' :: h' :: U') = 0 := by
        refine eq_zero_of_mdeg_lt (lt_of_le_of_lt (mdeg_opw_le L (d := U.length) ?_) ?_)
        · split_ifs
          · exact mdeg_single_le _ _
          · simp [mdeg]
        · rw [hlen]
          exact_mod_cast (show L.length + U.length < L.length + U.length + 2 by omega)
      have hsum : opw L (∑ v' ∈ pos n,
            Finsupp.single (Sum.inl (i, v') :: Sum.inr (v', y) :: U) 1)
          = ∑ v' ∈ pos n, Finsupp.single (L ++ Sum.inl (i, v') :: Sum.inr (v', y) :: U) 1 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun v' hv' => opw_single_of_irr ?_ 1
        refine irr_append_iff.2 ⟨hIrrL, ?_, ?_⟩
        · refine irr_cons (irr_cons_inr_congr (v' := v') hU) fun z hz => ?_
          simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hz
          subst hz
          simp [Bad, mem_pos.1 hv']
        · intro z hz w hw
          simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hw
          subst hw
          exact fun hb => hjunc z hz ((bad_inl_right z i v' v).1 hb)
      rw [actw_inl_bad i v x y U hv hx, map_sub, actw_inl_bad i v x y [] hv hx,
        Finsupp.sub_apply, hlow, hsum, Finsupp.finsetSum_apply, Finsupp.sub_apply,
        Finsupp.finsetSum_apply]
      have hz2 : ((if i = y then Finsupp.single ([] : List (CohnGen m n)) 1
          else 0 : Mod m n)) [g', h'] = 0 := by
        split_ifs <;> simp
      rw [hz2]
      by_cases hWU : W = L ∧ U' = U
      · obtain ⟨rfl, rfl⟩ := hWU
        rw [ite_eq_left ⟨rfl, rfl⟩, zero_sub, zero_sub]
        congr 1
        refine Finset.sum_congr rfl fun v' _ => ?_
        simp [Finsupp.single_apply, eq_comm]
      · rw [ite_eq_right hWU, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun v' _ => ?_
        rw [Finsupp.single_apply, ite_eq_right]
        intro hcon
        obtain ⟨e1, -, -, e4⟩ := (append_cons₂_eq_iff hW).1 hcon
        exact hWU ⟨e1, e4⟩
    · -- Cohn's move (9): `b_{v0} a_{0y} ↦ δ_{vy} - ∑_{i' ≠ 0} b_{vi'} a_{i'y}`.
      obtain ⟨hi, hx⟩ : (i : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      have hlow : (opw L (if v = y then Finsupp.single U 1 else 0))
          (W ++ g' :: h' :: U') = 0 := by
        refine eq_zero_of_mdeg_lt (lt_of_le_of_lt (mdeg_opw_le L (d := U.length) ?_) ?_)
        · split_ifs
          · exact mdeg_single_le _ _
          · simp [mdeg]
        · rw [hlen]
          exact_mod_cast (show L.length + U.length < L.length + U.length + 2 by omega)
      have hsum : opw L (∑ i' ∈ pos m,
            Finsupp.single (Sum.inr (v, i') :: Sum.inl (i', y) :: U) 1)
          = ∑ i' ∈ pos m, Finsupp.single (L ++ Sum.inr (v, i') :: Sum.inl (i', y) :: U) 1 := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i' hi' => opw_single_of_irr ?_ 1
        refine irr_append_iff.2 ⟨hIrrL, ?_, ?_⟩
        · refine irr_cons (irr_cons_inl_congr (i' := i') hU) fun z hz => ?_
          simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hz
          subst hz
          simp [Bad, mem_pos.1 hi']
        · intro z hz w hw
          simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hw
          subst hw
          exact fun hb => hjunc z hz ((bad_inr_right z v i' i).1 hb)
      rw [actw_inr_bad v i x y U hi hx, map_sub, actw_inr_bad v i x y [] hi hx,
        Finsupp.sub_apply, hlow, hsum, Finsupp.finsetSum_apply, Finsupp.sub_apply,
        Finsupp.finsetSum_apply]
      have hz2 : ((if v = y then Finsupp.single ([] : List (CohnGen m n)) 1
          else 0 : Mod m n)) [g', h'] = 0 := by
        split_ifs <;> simp
      rw [hz2]
      by_cases hWU : W = L ∧ U' = U
      · obtain ⟨rfl, rfl⟩ := hWU
        rw [ite_eq_left ⟨rfl, rfl⟩, zero_sub, zero_sub]
        congr 1
        refine Finset.sum_congr rfl fun i' _ => ?_
        simp [Finsupp.single_apply, eq_comm]
      · rw [ite_eq_right hWU, zero_sub, neg_eq_zero]
        refine Finset.sum_eq_zero fun i' _ => ?_
        rw [Finsupp.single_apply, ite_eq_right]
        intro hcon
        obtain ⟨e1, -, -, e4⟩ := (append_cons₂_eq_iff hW).1 hcon
        exact hWU ⟨e1, e4⟩
    · exact absurd hbad (by simp [Bad])
  · -- no forbidden factor at the junction: the words simply concatenate
    have hok : ∀ z ∈ (h :: U).head?, ¬ Bad g z := by
      intro z hz
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hz
      exact hz ▸ hbad
    have hokh : ∀ z ∈ ([h] : List (CohnGen m n)).head?, ¬ Bad g z := by
      intro z hz
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hz
      exact hz ▸ hbad
    have hIrr : Irr (L ++ g :: h :: U) := by
      refine irr_append_iff.2 ⟨hIrrL, irr_cons hU hok, fun z hz w hw => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hw
      subst hw
      exact hjunc z hz
    rw [actw_of_not_bad g _ hok, opw_single_of_irr hIrr 1, actw_of_not_bad g _ hokh,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases hWU : W = L ∧ U' = U
    · obtain ⟨rfl, rfl⟩ := hWU
      simp
    · rw [ite_eq_right hWU, ite_eq_right]
      intro hcon
      obtain ⟨e1, -, -, e4⟩ := (append_cons₂_eq_iff hW).1 hcon
      exact hWU ⟨e1, e4⟩

/-! ### Reindexing a `Finsupp` sum along an injection -/

/-- Replace the sum over the support of `t` by a sum over an index set `κ` whose image
contains every `i ∈ t.support` at which `f` does not vanish. -/
theorem sum_support_reindex {ι κ : Type*} [Fintype κ]
    (t : ι →₀ ℤ) (f : ι → ℤ) (e : κ → ι) (he : Function.Injective e)
    (h0 : ∀ i ∈ t.support, (∀ k, i ≠ e k) → f i = 0) :
    ∑ i ∈ t.support, t i * f i = ∑ k : κ, t (e k) * f (e k) := by
  classical
  have himg : ∑ i ∈ Finset.univ.image e, t i * f i = ∑ k : κ, t (e k) * f (e k) :=
    Finset.sum_image fun a _ b _ hab => he hab
  have hsub1 : t.support ⊆ t.support ∪ Finset.univ.image e := Finset.subset_union_left
  have hsub2 : Finset.univ.image e ⊆ t.support ∪ Finset.univ.image e := Finset.subset_union_right
  rw [← himg, Finset.sum_subset hsub1 (fun i _ hi => by
        rw [Finsupp.notMem_support_iff.1 hi, zero_mul]),
    Finset.sum_subset hsub2 ?_]
  intro i hi hni
  rcases Finset.mem_union.1 hi with h | h
  · rw [h0 i h fun k hk => hni (Finset.mem_image.2 ⟨k, Finset.mem_univ k, hk.symm⟩), mul_zero]
  · exact absurd h hni

/-! ### Top-degree coefficients of a product of normal forms -/

theorem opw_apply_expand (l : List (CohnGen m n)) (s : Mod m n) (T : List (CohnGen m n)) :
    (opw l s) T = ∑ u ∈ s.support, s u * (opw l (Finsupp.single u 1)) T := by
  conv_lhs => rw [← Finsupp.sum_single s]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [show Finsupp.single u (s u) = s u • Finsupp.single u (1 : ℤ) by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, Finsupp.smul_apply, smul_eq_mul]

theorem opw_single_coeff_of_short {L u W U : List (CohnGen m n)} {g' h' : CohnGen m n}
    (hlt : L.length + u.length < W.length + U.length + 2) :
    (opw L (Finsupp.single u 1)) (W ++ g' :: h' :: U) = 0 := by
  have hlen : (W ++ g' :: h' :: U).length = W.length + U.length + 2 := by
    simp only [List.length_append, List.length_cons]; omega
  refine eq_zero_of_mdeg_lt (lt_of_le_of_lt (mdeg_opw_le L (mdeg_single_le u 1)) ?_)
  rw [hlen]
  exact_mod_cast hlt

/-- The left word does not end where the target word does: no contribution. -/
theorem opw_single_top_coeff_of_ne_left {L u W U : List (CohnGen m n)} {g' h' : CohnGen m n}
    {p q : ℕ} (hL : Irr L) (hu : Irr u) (hLp : L.length ≤ p) (huq : u.length ≤ q)
    (hW : W.length + 1 = p) (hU : U.length + 1 = q) (hne : ∀ g, L ≠ W ++ [g]) :
    (opw L (Finsupp.single u 1)) (W ++ g' :: h' :: U) = 0 := by
  by_cases hlt : L.length + u.length < W.length + U.length + 2
  · exact opw_single_coeff_of_short hlt
  obtain ⟨L', g, rfl⟩ : ∃ L' g, L = L' ++ [g] := by
    rcases List.eq_nil_or_concat L with rfl | ⟨L', g, hLg⟩
    · simp only [List.length_nil] at hLp hlt; omega
    · exact ⟨L', g, by rw [hLg, List.concat_eq_append]⟩
  obtain ⟨h, U', rfl⟩ : ∃ h U', u = h :: U' := by
    rcases u with _ | ⟨h, U'⟩
    · simp only [List.length_nil] at huq hlt; omega
    · exact ⟨h, U', rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hLp huq hlt
  have hW' : W.length = L'.length := by omega
  have hU' : U.length = U'.length := by omega
  rw [opw_top_coeff hL hu hW' hU', ite_eq_right]
  rintro ⟨rfl, -⟩
  exact hne g rfl

/-- The right word does not begin where the target word does: no contribution. -/
theorem opw_single_top_coeff_of_ne_right {u W U : List (CohnGen m n)} {g g' h' : CohnGen m n}
    {q : ℕ} (hL : Irr (W ++ [g])) (hu : Irr u) (huq : u.length ≤ q)
    (hU : U.length + 1 = q) (hne : ∀ h, u ≠ h :: U) :
    (opw (W ++ [g]) (Finsupp.single u 1)) (W ++ g' :: h' :: U) = 0 := by
  by_cases hlt : (W ++ [g]).length + u.length < W.length + U.length + 2
  · exact opw_single_coeff_of_short hlt
  obtain ⟨h, U', rfl⟩ : ∃ h U', u = h :: U' := by
    rcases u with _ | ⟨h, U'⟩
    · simp only [List.length_append, List.length_cons, List.length_nil] at hlt; omega
    · exact ⟨h, U', rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at huq hlt
  have hU' : U.length = U'.length := by omega
  rw [opw_top_coeff hL hu rfl hU', ite_eq_right]
  rintro ⟨-, rfl⟩
  exact hne h rfl

/-- **The junction coefficient.**  The words match up: the coefficient is the one read off
from Cohn's reduction of the single forbidden (or allowed) factor `g h`. -/
theorem opw_single_top_coeff_eq {W U : List (CohnGen m n)} {g h g' h' : CohnGen m n}
    (hL : Irr (W ++ [g])) (hu : Irr (h :: U)) :
    (opw (W ++ [g]) (Finsupp.single (h :: U) 1)) (W ++ g' :: h' :: U)
      = (actw g [h]) [g', h'] := by
  rw [opw_top_coeff hL hu rfl rfl]
  simp

/-! ### The graded multiplication table

`(actw g [h]) [g', h']` is the coefficient `c^{gh}_{g'h'}` of the associated graded ring
`ℤ⟨a, b⟩/(AB, BA)`: the coefficient of `g' h'` in Cohn's reduction of the two-letter word
`g h`.  The four lemmas `coeff_aa`, `coeff_bb`, `coeff_ab`, `coeff_ba` evaluate it for each
shape of the target pair `(g', h')`, and the `sum_pair_*` lemmas evaluate the resulting
two-term sum. -/

theorem coeff_ll (a b : Fin m × Fin n) (g' h' : CohnGen m n) :
    (actw (Sum.inl a) [Sum.inl b]) [g', h']
      = if g' = Sum.inl a ∧ h' = Sum.inl b then 1 else 0 := by
  rw [actw_of_not_bad _ _ (by simp [Bad]), Finsupp.single_apply]
  by_cases h : g' = Sum.inl a ∧ h' = Sum.inl b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro hc
    simp only [List.cons.injEq] at hc
    exact h ⟨hc.1.symm, hc.2.1.symm⟩

theorem coeff_rr (a b : Fin n × Fin m) (g' h' : CohnGen m n) :
    (actw (Sum.inr a) [Sum.inr b]) [g', h']
      = if g' = Sum.inr a ∧ h' = Sum.inr b then 1 else 0 := by
  rw [actw_of_not_bad _ _ (by simp [Bad]), Finsupp.single_apply]
  by_cases h : g' = Sum.inr a ∧ h' = Sum.inr b
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [ite_eq_right h, ite_eq_right]
    intro hc
    simp only [List.cons.injEq] at hc
    exact h ⟨hc.1.symm, hc.2.1.symm⟩

theorem coeff_lr (i : Fin m) (v w : Fin n) (k : Fin m) (g' h' : CohnGen m n) :
    (actw (Sum.inl (i, v)) [Sum.inr (w, k)]) [g', h']
      = if (v : ℕ) = 0 ∧ (w : ℕ) = 0 then
          -∑ v' ∈ pos n, (if g' = Sum.inl (i, v') ∧ h' = Sum.inr (v', k) then 1 else 0)
        else (if g' = Sum.inl (i, v) ∧ h' = Sum.inr (w, k) then 1 else 0) := by
  by_cases hb : (v : ℕ) = 0 ∧ (w : ℕ) = 0
  · rw [actw_inl_bad i v w k [] hb.1 hb.2, ite_eq_left hb, Finsupp.sub_apply,
      Finsupp.finsetSum_apply]
    have h0 : ((if i = k then Finsupp.single ([] : List (CohnGen m n)) 1
        else 0 : Mod m n)) [g', h'] = 0 := by split_ifs <;> simp
    rw [h0, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun v' _ => ?_
    rw [Finsupp.single_apply]
    by_cases h : g' = Sum.inl (i, v') ∧ h' = Sum.inr (v', k)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hc
      simp only [List.cons.injEq] at hc
      exact h ⟨hc.1.symm, hc.2.1.symm⟩
  · rw [actw_of_not_bad _ _ (by simpa [Bad] using hb), ite_eq_right hb, Finsupp.single_apply]
    by_cases h : g' = Sum.inl (i, v) ∧ h' = Sum.inr (w, k)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hc
      simp only [List.cons.injEq] at hc
      exact h ⟨hc.1.symm, hc.2.1.symm⟩

theorem coeff_rl (v : Fin n) (i j : Fin m) (w : Fin n) (g' h' : CohnGen m n) :
    (actw (Sum.inr (v, i)) [Sum.inl (j, w)]) [g', h']
      = if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then
          -∑ i' ∈ pos m, (if g' = Sum.inr (v, i') ∧ h' = Sum.inl (i', w) then 1 else 0)
        else (if g' = Sum.inr (v, i) ∧ h' = Sum.inl (j, w) then 1 else 0) := by
  by_cases hb : (i : ℕ) = 0 ∧ (j : ℕ) = 0
  · rw [actw_inr_bad v i j w [] hb.1 hb.2, ite_eq_left hb, Finsupp.sub_apply,
      Finsupp.finsetSum_apply]
    have h0 : ((if v = w then Finsupp.single ([] : List (CohnGen m n)) 1
        else 0 : Mod m n)) [g', h'] = 0 := by split_ifs <;> simp
    rw [h0, zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Finsupp.single_apply]
    by_cases h : g' = Sum.inr (v, i') ∧ h' = Sum.inl (i', w)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hc
      simp only [List.cons.injEq] at hc
      exact h ⟨hc.1.symm, hc.2.1.symm⟩
  · rw [actw_of_not_bad _ _ (by simpa [Bad] using hb), ite_eq_right hb, Finsupp.single_apply]
    by_cases h : g' = Sum.inr (v, i) ∧ h' = Sum.inl (j, w)
    · obtain ⟨rfl, rfl⟩ := h; simp
    · rw [ite_eq_right h, ite_eq_right]
      intro hc
      simp only [List.cons.injEq] at hc
      exact h ⟨hc.1.symm, hc.2.1.symm⟩

/-- An `aa` junction is never forbidden and is never produced by a reduction. -/
theorem coeff_aa (i k : Fin m) (j l : Fin n) (g h : CohnGen m n) :
    (actw g [h]) [Sum.inl (i, j), Sum.inl (k, l)]
      = if g = Sum.inl (i, j) ∧ h = Sum.inl (k, l) then 1 else 0 := by
  rcases g with ⟨i₁, v₁⟩ | ⟨v₁, i₁⟩ <;> rcases h with ⟨j₁, w₁⟩ | ⟨w₁, j₁⟩
  · rw [coeff_ll]; simp [eq_comm]
  · rw [coeff_lr]; simp
  · rw [coeff_rl]; simp
  · rw [coeff_rr]; simp

/-- A `bb` junction is never forbidden and is never produced by a reduction. -/
theorem coeff_bb (v w : Fin n) (i j : Fin m) (g h : CohnGen m n) :
    (actw g [h]) [Sum.inr (v, i), Sum.inr (w, j)]
      = if g = Sum.inr (v, i) ∧ h = Sum.inr (w, j) then 1 else 0 := by
  rcases g with ⟨i₁, v₁⟩ | ⟨v₁, i₁⟩ <;> rcases h with ⟨j₁, w₁⟩ | ⟨w₁, j₁⟩
  · rw [coeff_ll]; simp
  · rw [coeff_lr]; simp
  · rw [coeff_rl]; simp
  · rw [coeff_rr]; simp [eq_comm]

/-- An `ab` junction `a_{ij} b_{kl}` that is not forbidden: the direct term, plus the
correction coming from Cohn's move (8) when `j = k ≠ 0`. -/
theorem coeff_ab (i : Fin m) (j k : Fin n) (l : Fin m) (z : Fin n) (hz : (z : ℕ) = 0)
    (hjk : ¬ ((j : ℕ) = 0 ∧ (k : ℕ) = 0)) (g h : CohnGen m n) :
    (actw g [h]) [Sum.inl (i, j), Sum.inr (k, l)]
      = (if g = Sum.inl (i, j) ∧ h = Sum.inr (k, l) then 1 else 0)
        - (if j = k ∧ g = Sum.inl (i, z) ∧ h = Sum.inr (z, l) then 1 else 0) := by
  rcases g with ⟨i₁, v₁⟩ | ⟨v₁, i₁⟩ <;> rcases h with ⟨j₁, w₁⟩ | ⟨w₁, j₁⟩
  · rw [coeff_ll]; simp
  · rw [coeff_lr]
    by_cases hb : (v₁ : ℕ) = 0 ∧ (w₁ : ℕ) = 0
    · have hvz : v₁ = z := Fin.ext (hb.1.trans hz.symm)
      have hwz : w₁ = z := Fin.ext (hb.2.trans hz.symm)
      subst hvz
      subst hwz
      rw [ite_eq_left hb]
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, eq_comm]
      rw [show ((if (i = i₁ ∧ j = w₁) ∧ k = w₁ ∧ l = j₁ then (1 : ℤ) else 0)) = 0 from by
        rw [ite_eq_right]; rintro ⟨⟨-, rfl⟩, rfl, -⟩; exact hjk ⟨hz, hz⟩, zero_sub]
      congr 1
      by_cases hjk2 : j = k
      · subst hjk2
        have hjne : j ∈ pos n := mem_pos.2 fun h0 => hjk ⟨h0, h0⟩
        rw [Finset.sum_eq_single_of_mem j hjne fun x _ hx => by
          rw [ite_eq_right]; rintro ⟨⟨-, rfl⟩, -, -⟩; exact hx rfl]
        simp
      · rw [ite_eq_right fun hc => hjk2 hc.1]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨⟨-, e1⟩, e2, -⟩
        exact hjk2 (e1.trans e2.symm)
    · rw [ite_eq_right hb]
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
      rw [show (if j = k ∧ (i₁ = i ∧ v₁ = z) ∧ w₁ = z ∧ j₁ = l then (1 : ℤ) else 0) = 0 from by
        rw [ite_eq_right]; rintro ⟨-, ⟨-, rfl⟩, rfl, -⟩; exact hb ⟨hz, hz⟩, sub_zero]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rw [coeff_rl]; simp
  · rw [coeff_rr]; simp

/-- A `ba` junction `b_{vi} a_{jw}` that is not forbidden: the direct term, plus the
correction coming from Cohn's move (9) when `i = j ≠ 0`. -/
theorem coeff_ba (v w : Fin n) (i j : Fin m) (y : Fin m) (hy : (y : ℕ) = 0)
    (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0)) (g h : CohnGen m n) :
    (actw g [h]) [Sum.inr (v, i), Sum.inl (j, w)]
      = (if g = Sum.inr (v, i) ∧ h = Sum.inl (j, w) then 1 else 0)
        - (if i = j ∧ g = Sum.inr (v, y) ∧ h = Sum.inl (y, w) then 1 else 0) := by
  rcases g with ⟨i₁, v₁⟩ | ⟨v₁, i₁⟩ <;> rcases h with ⟨j₁, w₁⟩ | ⟨w₁, j₁⟩
  · rw [coeff_ll]; simp
  · rw [coeff_lr]; simp
  · rw [coeff_rl]
    by_cases hb : (i₁ : ℕ) = 0 ∧ (j₁ : ℕ) = 0
    · have hiy : i₁ = y := Fin.ext (hb.1.trans hy.symm)
      have hjy : j₁ = y := Fin.ext (hb.2.trans hy.symm)
      subst hiy
      subst hjy
      rw [ite_eq_left hb]
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, eq_comm]
      rw [show ((if (v = v₁ ∧ i = j₁) ∧ j = j₁ ∧ w = w₁ then (1 : ℤ) else 0)) = 0 from by
        rw [ite_eq_right]; rintro ⟨⟨-, rfl⟩, rfl, -⟩; exact hij ⟨hy, hy⟩, zero_sub]
      congr 1
      by_cases hij2 : i = j
      · subst hij2
        have hine : i ∈ pos m := mem_pos.2 fun h0 => hij ⟨h0, h0⟩
        rw [Finset.sum_eq_single_of_mem i hine fun x _ hx => by
          rw [ite_eq_right]; rintro ⟨⟨-, rfl⟩, -, -⟩; exact hx rfl]
        simp
      · rw [ite_eq_right fun hc => hij2 hc.1]
        refine (Finset.sum_eq_zero fun x _ => ?_).symm
        rw [ite_eq_right]
        rintro ⟨⟨-, e1⟩, e2, -⟩
        exact hij2 (e1.trans e2.symm)
    · rw [ite_eq_right hb]
      simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq]
      rw [show (if i = j ∧ (v₁ = v ∧ i₁ = y) ∧ j₁ = y ∧ w₁ = w then (1 : ℤ) else 0) = 0 from by
        rw [ite_eq_right]; rintro ⟨-, ⟨-, rfl⟩, rfl, -⟩; exact hb ⟨hy, hy⟩, sub_zero]
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
      · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rw [coeff_rr]; simp

theorem sum_pair_aa (A B : CohnGen m n → ℤ) (i k : Fin m) (j l : Fin n) :
    ∑ g : CohnGen m n, A g *
        ∑ h : CohnGen m n, B h * (actw g [h]) [Sum.inl (i, j), Sum.inl (k, l)]
      = A (Sum.inl (i, j)) * B (Sum.inl (k, l)) := by
  simp [coeff_aa, mul_ite, ite_and, Finset.sum_ite_eq']

theorem sum_pair_bb (A B : CohnGen m n → ℤ) (v w : Fin n) (i j : Fin m) :
    ∑ g : CohnGen m n, A g *
        ∑ h : CohnGen m n, B h * (actw g [h]) [Sum.inr (v, i), Sum.inr (w, j)]
      = A (Sum.inr (v, i)) * B (Sum.inr (w, j)) := by
  simp [coeff_bb, mul_ite, ite_and, Finset.sum_ite_eq']

theorem sum_pair_ab (A B : CohnGen m n → ℤ) (i : Fin m) (j k : Fin n) (l : Fin m) (z : Fin n)
    (hz : (z : ℕ) = 0) (hjk : ¬ ((j : ℕ) = 0 ∧ (k : ℕ) = 0)) :
    ∑ g : CohnGen m n, A g *
        ∑ h : CohnGen m n, B h * (actw g [h]) [Sum.inl (i, j), Sum.inr (k, l)]
      = A (Sum.inl (i, j)) * B (Sum.inr (k, l))
        - (if j = k then A (Sum.inl (i, z)) * B (Sum.inr (z, l)) else 0) := by
  simp [coeff_ab i j k l z hz hjk, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_and,
    Finset.sum_ite_eq']

theorem sum_pair_ba (A B : CohnGen m n → ℤ) (v w : Fin n) (i j : Fin m) (y : Fin m)
    (hy : (y : ℕ) = 0) (hij : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0)) :
    ∑ g : CohnGen m n, A g *
        ∑ h : CohnGen m n, B h * (actw g [h]) [Sum.inr (v, i), Sum.inl (j, w)]
      = A (Sum.inr (v, i)) * B (Sum.inl (j, w))
        - (if i = j then A (Sum.inr (v, y)) * B (Sum.inl (y, w)) else 0) := by
  simp [coeff_ba v w i j y hy hij, mul_sub, Finset.sum_sub_distrib, mul_ite, ite_and,
    Finset.sum_ite_eq']

/-- The degree of a nonzero normal form is attained. -/
theorem exists_mem_support_length_eq {t : Mod m n} {p : ℕ} (h : mdeg t = (p : WithBot ℕ)) :
    ∃ l ∈ t.support, l.length = p := by
  by_contra hc
  push Not at hc
  have hne : t ≠ 0 := by
    rintro rfl
    simp only [mdeg_zero] at h
    exact absurd h.symm (by simp)
  obtain ⟨l₀, hl₀⟩ : t.support.Nonempty :=
    Finset.nonempty_of_ne_empty (by simpa [Finsupp.support_eq_empty] using hne)
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · exact absurd (Nat.le_zero.1 (mdeg_le_iff.1 (le_of_eq h) l₀ hl₀)) (hc l₀ hl₀)
    · exact hp
  have hle : mdeg t ≤ ((p - 1 : ℕ) : WithBot ℕ) := mdeg_le fun l hl => by
    have h1 := mdeg_le_iff.1 (le_of_eq h) l hl
    have h2 := hc l hl
    omega
  rw [h] at hle
  have : p ≤ p - 1 := by exact_mod_cast hle
  omega

end CohnNF

/-- **A presentation of Cohn's `V_{m,n}`**: a surjection from the free algebra on the `2mn`
generators satisfying `AB = I_m` and `BA = I_n`. -/
structure CohnPres (m n : ℕ) (R : Type*) [Ring R] where
  /-- The presenting homomorphism. -/
  φ : CohnFree m n →+* R
  /-- `R` is generated by the `a`'s and `b`'s. -/
  surj : Function.Surjective φ
  /-- Cohn's relation (4): `AB = I_m`. -/
  rel_AB : ∀ i k : Fin m, ∑ v : Fin n, φ (cohnA i v) * φ (cohnB v k) = if i = k then 1 else 0
  /-- Cohn's relation (5): `BA = I_n`. -/
  rel_BA : ∀ v w : Fin n, ∑ i : Fin m, φ (cohnB v i) * φ (cohnA i w) = if v = w then 1 else 0
  /-- `R` is presented by *exactly* those relations, not by more: the canonical representation
  `CohnNF.rho` of the free algebra on the irreducible words factors through `R`.  (This is the
  only instance of the universal property of `V_{m,n}` that is needed, and it is what makes the
  normal form below a statement about `R`.) -/
  rep : R →+* Module.End ℤ ↥(CohnNF.Nsub m n)
  /-- The factorisation. -/
  rep_φ : ∀ f : CohnFree m n, rep (φ f) = CohnNF.rho m n f

namespace CohnPres

variable {R : Type*} [Ring R] (P : CohnPres m n R)

/-- The image in `R` of a word in the generators. -/
def mon (l : List (CohnGen m n)) : R := (l.map fun g => P.φ (FreeAlgebra.ι ℤ g)).prod

@[simp] theorem mon_nil : P.mon [] = 1 := by simp [mon]

theorem mon_cons (g : CohnGen m n) (l : List (CohnGen m n)) :
    P.mon (g :: l) = P.φ (FreeAlgebra.ι ℤ g) * P.mon l := by simp [mon]

theorem mon_append (l l' : List (CohnGen m n)) : P.mon (l ++ l') = P.mon l * P.mon l' := by
  simp [mon, List.prod_append]

/-! ### Cohn's length filtration -/

/-- `Fil d` is the `ℤ`-span of the images of the words of length `≤ d`.  Cohn's filtration
(Cohn 1966 p. 223) is "the degree in the generators of the normal form"; since his
reduction moves never raise the degree, an element lies in `Fil d` exactly when its normal form
has degree `≤ d`. -/
def Fil (d : ℕ) : Submodule ℤ R :=
  Submodule.span ℤ {x | ∃ l : List (CohnGen m n), l.length ≤ d ∧ x = P.mon l}

theorem mon_mem_Fil {l : List (CohnGen m n)} {d : ℕ} (h : l.length ≤ d) : P.mon l ∈ P.Fil d :=
  Submodule.subset_span ⟨l, h, rfl⟩

theorem Fil_mono {d e : ℕ} (h : d ≤ e) : P.Fil d ≤ P.Fil e :=
  Submodule.span_mono fun _ ⟨l, hl, hx⟩ => ⟨l, hl.trans h, hx⟩

theorem one_mem_Fil (d : ℕ) : (1 : R) ∈ P.Fil d := by
  simpa using P.mon_mem_Fil (l := []) (d := d) (by simp)

theorem mul_mem_Fil {x y : R} {d e : ℕ} (hx : x ∈ P.Fil d) (hy : y ∈ P.Fil e) :
    x * y ∈ P.Fil (d + e) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨l, hl, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
          obtain ⟨l', hl', rfl⟩ := hy
          rw [← P.mon_append]
          exact P.mon_mem_Fil (by simp; omega)
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => simp
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- Every element of `R` has some finite degree. -/
theorem exists_mem_Fil (x : R) : ∃ d, x ∈ P.Fil d := by
  obtain ⟨f, rfl⟩ := P.surj x
  induction f using FreeAlgebra.induction with
  | grade0 r =>
      refine ⟨0, ?_⟩
      have : P.φ (algebraMap ℤ (CohnFree m n) r) = r • (1 : R) := by
        simp [zsmul_eq_mul]
      rw [this]
      exact Submodule.smul_mem _ _ (P.one_mem_Fil 0)
  | grade1 g =>
      refine ⟨1, ?_⟩
      have : P.φ (FreeAlgebra.ι ℤ g) = P.mon [g] := by simp [mon]
      rw [this]
      exact P.mon_mem_Fil (by simp)
  | mul f g hf hg =>
      obtain ⟨d, hd⟩ := hf
      obtain ⟨e, he⟩ := hg
      exact ⟨d + e, by rw [map_mul]; exact P.mul_mem_Fil hd he⟩
  | add f g hf hg =>
      obtain ⟨d, hd⟩ := hf
      obtain ⟨e, he⟩ := hg
      exact ⟨max d e, by
        rw [map_add]
        exact add_mem (P.Fil_mono (le_max_left d e) hd) (P.Fil_mono (le_max_right d e) he)⟩

/-- The least `d` with `x ∈ Fil d`. -/
noncomputable def degN (x : R) : ℕ := sInf {d | x ∈ P.Fil d}

theorem mem_Fil_degN (x : R) : x ∈ P.Fil (P.degN x) :=
  by obtain ⟨d, hd⟩ := P.exists_mem_Fil x; exact Nat.sInf_mem (s := {d | x ∈ P.Fil d}) ⟨d, hd⟩

theorem degN_le {x : R} {d : ℕ} (h : x ∈ P.Fil d) : P.degN x ≤ d := Nat.sInf_le h

@[simp] theorem degN_one : P.degN 1 = 0 := Nat.le_zero.1 (P.degN_le (P.one_mem_Fil 0))

theorem degN_neg (x : R) : P.degN (-x) = P.degN x := by
  have h : ∀ y : R, P.degN (-y) ≤ P.degN y := fun y =>
    P.degN_le (neg_mem (P.mem_Fil_degN y))
  exact le_antisymm (h x) (by simpa using h (-x))

open scoped Classical in
/-- **Cohn's degree function** on a ring presented by `α_{m,n}`. -/
noncomputable def deg (x : R) : WithBot ℕ := if x = 0 then ⊥ else (P.degN x : WithBot ℕ)

theorem deg_zero : P.deg (0 : R) = ⊥ := by
  classical simp [deg]

theorem deg_of_ne_zero {x : R} (h : x ≠ 0) : P.deg x = (P.degN x : WithBot ℕ) := by
  classical simp [deg, h]

theorem deg_eq_bot_iff (x : R) : P.deg x = ⊥ ↔ x = 0 := by
  rcases eq_or_ne x 0 with rfl | h
  · simp [P.deg_zero]
  · simp [P.deg_of_ne_zero h, h]

theorem deg_one [Nontrivial R] : P.deg (1 : R) = 0 := by
  rw [P.deg_of_ne_zero one_ne_zero, P.degN_one]; rfl

theorem deg_sub_le (x y : R) : P.deg (x - y) ≤ max (P.deg x) (P.deg y) := by
  rcases eq_or_ne (x - y) 0 with h | h
  · rw [h, P.deg_zero]; exact bot_le
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_sub] at h ⊢
    rw [P.deg_of_ne_zero h, P.degN_neg]
    rcases eq_or_ne y 0 with rfl | hy
    · simp at h
    · rw [P.deg_of_ne_zero hy]
      exact le_max_right _ _
  rcases eq_or_ne y 0 with rfl | hy
  · rw [sub_zero] at h ⊢
    exact le_max_left _ _
  rw [P.deg_of_ne_zero h, P.deg_of_ne_zero hx, P.deg_of_ne_zero hy]
  have hmem : x - y ∈ P.Fil (max (P.degN x) (P.degN y)) :=
    sub_mem (P.Fil_mono (le_max_left _ _) (P.mem_Fil_degN x))
      (P.Fil_mono (le_max_right _ _) (P.mem_Fil_degN y))
  have hle : (P.degN (x - y) : WithBot ℕ) ≤ ((max (P.degN x) (P.degN y) : ℕ) : WithBot ℕ) := by
    exact_mod_cast P.degN_le hmem
  refine hle.trans (le_of_eq ?_)
  rcases le_total (P.degN x) (P.degN y) with h' | h'
  · rw [max_eq_right h', max_eq_right (by exact_mod_cast h' : (P.degN x : WithBot ℕ) ≤ _)]
  · rw [max_eq_left h', max_eq_left (by exact_mod_cast h' : (P.degN y : WithBot ℕ) ≤ _)]

theorem deg_mul_le (x y : R) : P.deg (x * y) ≤ P.deg x + P.deg y := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [zero_mul, P.deg_zero]
  rcases eq_or_ne y 0 with rfl | hy
  · simp [mul_zero, P.deg_zero]
  rcases eq_or_ne (x * y) 0 with h | h
  · rw [h, P.deg_zero]; exact bot_le
  rw [P.deg_of_ne_zero h, P.deg_of_ne_zero hx, P.deg_of_ne_zero hy]
  have := P.degN_le (P.mul_mem_Fil (P.mem_Fil_degN x) (P.mem_Fil_degN y))
  exact_mod_cast this

/-- **Cohn's filtration** on a ring presented by `α_{m,n}` (Cohn 1966 p. 223). -/
noncomputable def filtration [Nontrivial R] : Filtration R where
  deg := P.deg
  deg_eq_bot := P.deg_eq_bot_iff
  deg_one := P.deg_one
  deg_sub_le := P.deg_sub_le
  deg_mul_le := P.deg_mul_le

@[simp] theorem filtration_deg [Nontrivial R] (x : R) : P.filtration.deg x = P.deg x := rfl

/-! ### Cohn's normal form, transported to `R` -/

theorem mon_cons₂ (g h : CohnGen m n) (t : List (CohnGen m n)) :
    P.mon (g :: h :: t) =
      P.φ (FreeAlgebra.ι ℤ g) * P.φ (FreeAlgebra.ι ℤ h) * P.mon t := by
  rw [mon_cons, mon_cons, mul_assoc]

/-- The `ℤ`-linear map `δ_l ↦ l` from the free module on words to `R`. -/
noncomputable def Phi : CohnNF.Mod m n →ₗ[ℤ] R := Finsupp.linearCombination ℤ P.mon

@[simp] theorem Phi_single (l : List (CohnGen m n)) (c : ℤ) :
    P.Phi (Finsupp.single l c) = c • P.mon l := by
  rw [Phi, Finsupp.linearCombination_single]

theorem Phi_comm (L : CohnNF.Mod m n →ₗ[ℤ] CohnNF.Mod m n) (r : R)
    (h : ∀ l : List (CohnGen m n), CohnNF.Irr l →
      P.Phi (L (Finsupp.single l 1)) = r * P.Phi (Finsupp.single l 1)) :
    ∀ t ∈ CohnNF.Nsub m n, P.Phi (L t) = r * P.Phi t := by
  intro t ht
  rw [CohnNF.Nsub, Finsupp.supported_eq_span_single] at ht
  induction ht using Submodule.span_induction with
  | mem y hy => obtain ⟨l, hl, rfl⟩ := hy; exact h l hl
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, map_add, hy, hz, map_add, mul_add]
  | smul c y _ hy => rw [map_smul, map_smul, hy, map_smul, mul_smul_comm]

/-- **`Φ` intertwines the action on words with multiplication in `R`.**  This is where the two
defining relations of `R` are used: they are exactly Cohn's reduction moves (8) and (9). -/
theorem Phi_op (hm : 0 < m) (hn : 0 < n) (g : CohnGen m n) :
    ∀ t ∈ CohnNF.Nsub m n, P.Phi (CohnNF.op g t) = P.φ (FreeAlgebra.ι ℤ g) * P.Phi t := by
  refine P.Phi_comm _ _ fun l hl => ?_
  rw [CohnNF.op_single, one_smul, Phi_single, one_smul]
  rcases l with _ | ⟨h, t⟩
  · rw [CohnNF.actw_of_not_bad g [] (by simp), Phi_single, one_smul, mon_cons, mon_nil]
  by_cases hbad : CohnNF.Bad g h
  · rcases g with ⟨i, v⟩ | ⟨v, i⟩ <;> rcases h with ⟨x, y⟩ | ⟨x, y⟩
    · exact absurd hbad (by simp [CohnNF.Bad])
    · obtain ⟨hv, hx⟩ : (v : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      have hvz : v = (⟨0, hn⟩ : Fin n) := Fin.ext hv
      have hxz : x = (⟨0, hn⟩ : Fin n) := Fin.ext hx
      rw [CohnNF.actw_inl_bad i v x y t hv hx, map_sub, map_sum]
      have hrhs : P.φ (FreeAlgebra.ι ℤ (Sum.inl (i, v))) * P.mon (Sum.inr (x, y) :: t)
          = P.φ (cohnA i ⟨0, hn⟩) * P.φ (cohnB ⟨0, hn⟩ y) * P.mon t := by
        rw [P.mon_cons, ← mul_assoc, hvz, hxz]; rfl
      have hterm : ∀ v' ∈ CohnNF.pos n,
          P.Phi (Finsupp.single (Sum.inl (i, v') :: Sum.inr (v', y) :: t) 1)
            = P.φ (cohnA i v') * P.φ (cohnB v' y) * P.mon t := by
        intro v' _
        rw [Phi_single, one_smul, P.mon_cons₂]; rfl
      have hif : P.Phi (if i = y then Finsupp.single t 1 else 0)
          = (if i = y then (1 : R) else 0) * P.mon t := by
        split_ifs <;> simp
      rw [hrhs, Finset.sum_congr rfl hterm, hif]
      have key := P.rel_AB i y
      rw [CohnNF.sum_univ_split hn] at key
      rw [← key, add_mul, Finset.sum_mul]
      abel
    · obtain ⟨hi, hx⟩ : (i : ℕ) = 0 ∧ (x : ℕ) = 0 := hbad
      have hiz : i = (⟨0, hm⟩ : Fin m) := Fin.ext hi
      have hxz : x = (⟨0, hm⟩ : Fin m) := Fin.ext hx
      rw [CohnNF.actw_inr_bad v i x y t hi hx, map_sub, map_sum]
      have hrhs : P.φ (FreeAlgebra.ι ℤ (Sum.inr (v, i))) * P.mon (Sum.inl (x, y) :: t)
          = P.φ (cohnB v ⟨0, hm⟩) * P.φ (cohnA ⟨0, hm⟩ y) * P.mon t := by
        rw [P.mon_cons, ← mul_assoc, hiz, hxz]; rfl
      have hterm : ∀ i' ∈ CohnNF.pos m,
          P.Phi (Finsupp.single (Sum.inr (v, i') :: Sum.inl (i', y) :: t) 1)
            = P.φ (cohnB v i') * P.φ (cohnA i' y) * P.mon t := by
        intro i' _
        rw [Phi_single, one_smul, P.mon_cons₂]; rfl
      have hif : P.Phi (if v = y then Finsupp.single t 1 else 0)
          = (if v = y then (1 : R) else 0) * P.mon t := by
        split_ifs <;> simp
      rw [hrhs, Finset.sum_congr rfl hterm, hif]
      have key := P.rel_BA v y
      rw [CohnNF.sum_univ_split hm] at key
      rw [← key, add_mul, Finset.sum_mul]
      abel
    · exact absurd hbad (by simp [CohnNF.Bad])
  · have hok : ∀ h' ∈ (h :: t).head?, ¬ CohnNF.Bad g h' := by
      intro h' hh'
      simp only [List.head?_cons, Option.mem_def, Option.some_inj] at hh'
      exact hh' ▸ hbad
    rw [CohnNF.actw_of_not_bad g _ hok, Phi_single, one_smul, mon_cons]


/-- `Φ`, restricted to the span of the irreducible words. -/
noncomputable def PhiN : ↥(CohnNF.Nsub m n) →ₗ[ℤ] R :=
  P.Phi ∘ₗ (CohnNF.Nsub m n).subtype

@[simp] theorem PhiN_apply (x : ↥(CohnNF.Nsub m n)) :
    P.PhiN x = P.Phi (x : CohnNF.Mod m n) := rfl

theorem PhiN_rho (hm : 0 < m) (hn : 0 < n) (f : CohnFree m n) :
    ∀ x : ↥(CohnNF.Nsub m n), P.PhiN (CohnNF.rho m n f x) = P.φ f * P.PhiN x := by
  induction f using FreeAlgebra.induction with
  | grade0 r =>
      intro x
      rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul,
        show P.φ (algebraMap ℤ (CohnFree m n) r) = (r : R) by simp, zsmul_eq_mul]
  | grade1 g =>
      intro x
      rw [CohnNF.rho_ι]
      exact P.Phi_op hm hn g (x : CohnNF.Mod m n) x.property
  | mul p q hp hq =>
      intro x
      rw [map_mul, mul_apply_eq_comp, hp, hq, map_mul, mul_assoc]
  | add p q hp hq =>
      intro x
      rw [map_add, LinearMap.add_apply, map_add, hp, hq, map_add, add_mul]

/-- The **normal form** of `y`: its coordinates in the family of irreducible words. -/
noncomputable def ev (y : R) : ↥(CohnNF.Nsub m n) :=
  P.rep y ⟨Finsupp.single [] 1, CohnNF.single_mem_Nsub CohnNF.irr_nil 1⟩

theorem PhiN_one_mem : P.PhiN ⟨Finsupp.single ([] : List (CohnGen m n)) 1,
    CohnNF.single_mem_Nsub CohnNF.irr_nil 1⟩ = 1 := by
  rw [PhiN_apply, Phi_single, one_smul, mon_nil]

/-- **Cohn's normal form** (Cohn 1966 p. 221): every element of `V_{m,n}` is the sum of its
normal form, `y = ∑_l (ev y) l • l` over irreducible words `l`. -/
theorem PhiN_ev (hm : 0 < m) (hn : 0 < n) (y : R) : P.PhiN (P.ev y) = y := by
  obtain ⟨f, rfl⟩ := P.surj y
  rw [ev, P.rep_φ, P.PhiN_rho hm hn, P.PhiN_one_mem, mul_one]

/-- **Faithfulness of the normal form**: the irreducible words are `ℤ`-linearly independent in
`V_{m,n}`.  Together with `PhiN_ev` they are a `ℤ`-basis. -/
theorem ev_eq_zero_iff (hm : 0 < m) (hn : 0 < n) {y : R} : P.ev y = 0 ↔ y = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← P.PhiN_ev hm hn y, h, map_zero]
  · rw [h, ev, map_zero, LinearMap.zero_apply]

/-! ### The degree of the normal form

Cohn describes his filtration as "the degree in the generators of the normal form of an
element" (Cohn 1966 p. 223).  `nfdeg` is that description taken literally, and
`CohnPres.deg_eq_nfdeg` identifies it with the span-theoretic `CohnPres.deg` above. -/

/-- The word `l`, as an element of the free algebra `ℤ⟨a, b⟩`. -/
def monF (l : List (CohnGen m n)) : CohnFree m n := (l.map (FreeAlgebra.ι ℤ)).prod

@[simp] theorem monF_nil : monF ([] : List (CohnGen m n)) = 1 := rfl

theorem monF_cons (g : CohnGen m n) (l : List (CohnGen m n)) :
    monF (g :: l) = FreeAlgebra.ι ℤ g * monF l := rfl

theorem mon_eq_φ (l : List (CohnGen m n)) : P.mon l = P.φ (monF l) := by
  rw [mon, monF, map_list_prod, List.map_map]; rfl

theorem rho_monF_coe (l : List (CohnGen m n)) (x : ↥(CohnNF.Nsub m n)) :
    ((CohnNF.rho m n (monF l) x : ↥(CohnNF.Nsub m n)) : CohnNF.Mod m n)
      = CohnNF.opw l (x : CohnNF.Mod m n) := by
  induction l generalizing x with
  | nil => rw [monF_nil, map_one, one_apply_eq_self, CohnNF.opw_nil]
  | cons g l ih =>
      rw [monF_cons, map_mul, mul_apply_eq_comp, CohnNF.rho_ι, CohnNF.opN_coe, ih,
        CohnNF.opw_cons]

theorem rep_mon (l : List (CohnGen m n)) : P.rep (P.mon l) = CohnNF.rho m n (monF l) := by
  rw [P.mon_eq_φ, P.rep_φ]

theorem ev_mul_eq (x y : R) : P.ev (x * y) = P.rep x (P.ev y) := by
  rw [ev, ev, map_mul]; rfl

theorem ev_zero : P.ev (0 : R) = 0 := by rw [ev, map_zero]; rfl

theorem ev_add (x y : R) : P.ev (x + y) = P.ev x + P.ev y := by
  rw [ev, ev, ev, map_add]; rfl

theorem ev_zsmul (c : ℤ) (y : R) : P.ev (c • y) = c • P.ev y := by
  rw [ev, ev, map_zsmul, LinearMap.smul_apply]

theorem ev_mon_coe (l : List (CohnGen m n)) :
    (P.ev (P.mon l) : CohnNF.Mod m n) = CohnNF.opw l (Finsupp.single [] 1) := by
  rw [ev, P.rep_mon, rho_monF_coe l _]

/-- The **degree of the normal form** of `y`: the greatest length of an irreducible word
occurring in `y = ∑_l (ev y)_l · l`. -/
noncomputable def nfdeg (y : R) : WithBot ℕ := CohnNF.mdeg (P.ev y : CohnNF.Mod m n)

theorem nfdeg_eq_bot_iff (hm : 0 < m) (hn : 0 < n) (y : R) : P.nfdeg y = ⊥ ↔ y = 0 := by
  rw [nfdeg, CohnNF.mdeg_eq_bot_iff, ZeroMemClass.coe_eq_zero, P.ev_eq_zero_iff hm hn]

@[simp] theorem nfdeg_zero : P.nfdeg (0 : R) = ⊥ := by rw [nfdeg, P.ev_zero]; simp

theorem nfdeg_add_le (x y : R) : P.nfdeg (x + y) ≤ max (P.nfdeg x) (P.nfdeg y) := by
  rw [nfdeg, nfdeg, nfdeg, P.ev_add]
  exact_mod_cast CohnNF.mdeg_add_le (P.ev x : CohnNF.Mod m n) (P.ev y : CohnNF.Mod m n)

theorem nfdeg_zsmul_le (c : ℤ) (y : R) : P.nfdeg (c • y) ≤ P.nfdeg y := by
  rw [nfdeg, nfdeg, P.ev_zsmul]
  exact_mod_cast CohnNF.mdeg_smul_le c (P.ev y : CohnNF.Mod m n)

theorem nfdeg_mon_le (l : List (CohnGen m n)) : P.nfdeg (P.mon l) ≤ (l.length : WithBot ℕ) := by
  rw [nfdeg, P.ev_mon_coe]
  simpa using CohnNF.mdeg_opw_le (d := 0) l
    (by simpa using CohnNF.mdeg_single_le ([] : List (CohnGen m n)) 1)

theorem ev_mon_of_irr {l : List (CohnGen m n)} (hl : CohnNF.Irr l) :
    (P.ev (P.mon l) : CohnNF.Mod m n) = Finsupp.single l 1 := by
  rw [P.ev_mon_coe, CohnNF.opw_single_of_irr (by simpa using hl) 1, List.append_nil]

theorem nfdeg_le_of_mem_Fil {x : R} {d : ℕ} (h : x ∈ P.Fil d) :
    P.nfdeg x ≤ (d : WithBot ℕ) := by
  induction h using Submodule.span_induction with
  | mem z hz =>
      obtain ⟨l, hl, rfl⟩ := hz
      exact le_trans (P.nfdeg_mon_le l) (by exact_mod_cast hl)
  | zero => rw [P.nfdeg_zero]; exact bot_le
  | add z w _ _ hz hw => exact le_trans (P.nfdeg_add_le z w) (max_le hz hw)
  | smul c z _ hz => exact le_trans (P.nfdeg_zsmul_le c z) hz

theorem mem_Fil_of_nfdeg_le (hm : 0 < m) (hn : 0 < n) {x : R} {d : ℕ}
    (h : P.nfdeg x ≤ (d : WithBot ℕ)) : x ∈ P.Fil d := by
  have hx : x = ∑ l ∈ (P.ev x : CohnNF.Mod m n).support,
      (P.ev x : CohnNF.Mod m n) l • P.mon l := by
    conv_lhs => rw [← P.PhiN_ev hm hn x]
    rw [PhiN_apply, Phi, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [hx]
  exact sum_mem fun l hl => Submodule.smul_mem _ _ (P.mon_mem_Fil (CohnNF.mdeg_le_iff.1 h l hl))

/-- **Cohn's filtration is the degree of the normal form** (Cohn 1966 p. 223). -/
theorem deg_eq_nfdeg (hm : 0 < m) (hn : 0 < n) (x : R) : P.deg x = P.nfdeg x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [P.deg_zero, P.nfdeg_zero]
  · rw [P.deg_of_ne_zero hx]
    obtain ⟨e, he⟩ : ∃ e : ℕ, (e : WithBot ℕ) = P.nfdeg x :=
      WithBot.ne_bot_iff_exists.1 fun hb => hx ((P.nfdeg_eq_bot_iff hm hn x).1 hb)
    rw [← he]
    have h1 : P.degN x ≤ e := P.degN_le (P.mem_Fil_of_nfdeg_le hm hn (le_of_eq he.symm))
    have h2 : P.nfdeg x ≤ ((P.degN x : ℕ) : WithBot ℕ) := P.nfdeg_le_of_mem_Fil (P.mem_Fil_degN x)
    rw [← he] at h2
    rw [le_antisymm h1 (by exact_mod_cast h2)]

theorem ev_sum {ι : Type*} (S : Finset ι) (f : ι → R) :
    P.ev (∑ i ∈ S, f i) = ∑ i ∈ S, P.ev (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [P.ev_zero]
  | insert a S ha ih => rw [Finset.sum_insert ha, P.ev_add, ih, Finset.sum_insert ha]

/-- Cohn's normal form, written out: `x = ∑_l (ev x)_l · l` over the irreducible words. -/
theorem ev_eq_sum (hm : 0 < m) (hn : 0 < n) (x : R) :
    x = ∑ l ∈ (P.ev x : CohnNF.Mod m n).support, (P.ev x : CohnNF.Mod m n) l • P.mon l := by
  conv_lhs => rw [← P.PhiN_ev hm hn x]
  rw [PhiN_apply, Phi, Finsupp.linearCombination_apply, Finsupp.sum]

/-- **The coefficient formula (★).**  In the top degree `p + q` the normal form of a product is
computed by the multiplication of the associated graded ring: for a word `W ++ g' :: h' :: U`
of length `p + q` with `|W| = p - 1` and `|U| = q - 1`,

`(ev (x*y)) (W ++ g' :: h' :: U) = ∑_{g,h} c^{gh}_{g'h'} · (ev x)(W ++ [g]) · (ev y)(h :: U)`,

where `c^{gh}_{g'h'}` is the coefficient of `[g', h']` in `actw g [h]`.  Only `|l| = p` and
`|u| = q` can contribute in degree `p + q`, and then only the two letters at the junction
matter. -/
theorem ev_mul_coeff (hm : 0 < m) (hn : 0 < n) {x y : R} {p q : ℕ}
    (hx : P.nfdeg x ≤ (p : WithBot ℕ)) (hy : P.nfdeg y ≤ (q : WithBot ℕ))
    {W U : List (CohnGen m n)} (g' h' : CohnGen m n)
    (hW : W.length + 1 = p) (hU : U.length + 1 = q) :
    (P.ev (x * y) : CohnNF.Mod m n) (W ++ g' :: h' :: U)
      = ∑ g : CohnGen m n, (P.ev x : CohnNF.Mod m n) (W ++ [g]) *
          ∑ h : CohnGen m n, (P.ev y : CohnNF.Mod m n) (h :: U) *
            (CohnNF.actw g [h]) [g', h'] := by
  classical
  have hIrrt : ∀ l ∈ (P.ev x : CohnNF.Mod m n).support, CohnNF.Irr l := fun l hl =>
    CohnNF.irr_of_mem_Nsub (P.ev x).property hl
  have hIrrs : ∀ u ∈ (P.ev y : CohnNF.Mod m n).support, CohnNF.Irr u := fun u hu =>
    CohnNF.irr_of_mem_Nsub (P.ev y).property hu
  have hlent : ∀ l ∈ (P.ev x : CohnNF.Mod m n).support, l.length ≤ p := fun l hl =>
    CohnNF.mdeg_le_iff.1 hx l hl
  have hlens : ∀ u ∈ (P.ev y : CohnNF.Mod m n).support, u.length ≤ q := fun u hu =>
    CohnNF.mdeg_le_iff.1 hy u hu
  have hinjL : Function.Injective fun g : CohnGen m n => W ++ [g] := by
    intro a b hab; simpa using hab
  have hinjR : Function.Injective fun h : CohnGen m n => h :: U := by
    intro a b hab; simpa using hab
  have hT : (P.ev (x * y) : CohnNF.Mod m n) (W ++ g' :: h' :: U)
      = ∑ l ∈ (P.ev x : CohnNF.Mod m n).support, (P.ev x : CohnNF.Mod m n) l *
          (CohnNF.opw l (P.ev y : CohnNF.Mod m n)) (W ++ g' :: h' :: U) := by
    have h1 : P.ev (x * y)
        = ∑ l ∈ (P.ev x : CohnNF.Mod m n).support,
            (P.ev x : CohnNF.Mod m n) l • P.ev (P.mon l * y) := by
      conv_lhs => rw [P.ev_eq_sum hm hn x]
      rw [Finset.sum_mul, P.ev_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_mul_assoc, P.ev_zsmul]
    rw [h1, Submodule.coe_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [SetLike.val_smul, Finsupp.smul_apply, smul_eq_mul, P.ev_mul_eq, P.rep_mon, rho_monF_coe]
  have h0L : ∀ l ∈ (P.ev x : CohnNF.Mod m n).support, (∀ g : CohnGen m n, l ≠ W ++ [g]) →
      (CohnNF.opw l (P.ev y : CohnNF.Mod m n)) (W ++ g' :: h' :: U) = 0 := by
    intro l hl hne
    rw [CohnNF.opw_apply_expand]
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [CohnNF.opw_single_top_coeff_of_ne_left (hIrrt l hl) (hIrrs u hu) (hlent l hl)
      (hlens u hu) hW hU hne, mul_zero]
  rw [hT, CohnNF.sum_support_reindex (P.ev x : CohnNF.Mod m n)
    (fun l => (CohnNF.opw l (P.ev y : CohnNF.Mod m n)) (W ++ g' :: h' :: U))
    (fun g : CohnGen m n => W ++ [g]) hinjL h0L]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hzg : (P.ev x : CohnNF.Mod m n) (W ++ [g]) = 0
  · rw [hzg, zero_mul, zero_mul]
  have hIrrWg : CohnNF.Irr (W ++ [g]) := hIrrt _ (Finsupp.mem_support_iff.2 hzg)
  have h0R : ∀ u ∈ (P.ev y : CohnNF.Mod m n).support, (∀ h : CohnGen m n, u ≠ h :: U) →
      (CohnNF.opw (W ++ [g]) (Finsupp.single u 1)) (W ++ g' :: h' :: U) = 0 := fun u hu hne =>
    CohnNF.opw_single_top_coeff_of_ne_right hIrrWg (hIrrs u hu) (hlens u hu) hU hne
  congr 1
  rw [CohnNF.opw_apply_expand, CohnNF.sum_support_reindex (P.ev y : CohnNF.Mod m n)
    (fun u => (CohnNF.opw (W ++ [g]) (Finsupp.single u 1)) (W ++ g' :: h' :: U))
    (fun h : CohnGen m n => h :: U) hinjR h0R]
  refine Finset.sum_congr rfl fun h _ => ?_
  by_cases hzh : (P.ev y : CohnNF.Mod m n) (h :: U) = 0
  · rw [hzh, zero_mul, zero_mul]
  · rw [CohnNF.opw_single_top_coeff_eq hIrrWg (hIrrs _ (Finsupp.mem_support_iff.2 hzh))]

/-! ### Cohn's Theorem 5.2: the filtration is a valuation

The four cases of the argument that the associated graded ring `ℤ⟨a, b⟩/(AB, BA)` is a domain
for `2 ≤ m ≤ n` (Cohn 1966 pp. 223–224).  The `aa` and `bb` junctions are never touched by
a reduction; the mixed ones need the correction term, and that is where `n ≥ 2` (case `ab`) and
`m ≥ 2` (case `ba`) are used. -/

theorem le_nfdeg_mul_of_coeff_ne_zero {x y : R} {p q : ℕ} {W U : List (CohnGen m n)}
    {g' h' : CohnGen m n} (hW : W.length + 1 = p) (hU : U.length + 1 = q)
    (hne : (P.ev (x * y) : CohnNF.Mod m n) (W ++ g' :: h' :: U) ≠ 0) :
    ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
  have hmem := CohnNF.le_mdeg (Finsupp.mem_support_iff.2 hne)
  have hlen : (W ++ g' :: h' :: U).length = p + q := by
    simp only [List.length_append, List.length_cons]; omega
  rwa [hlen] at hmem

theorem le_nfdeg_mul_aux (hm : 0 < m) (hn : 0 < n) {x y : R} {p q : ℕ}
    (hxp : P.nfdeg x ≤ (p : WithBot ℕ)) (hyq : P.nfdeg y ≤ (q : WithBot ℕ))
    {W U : List (CohnGen m n)} {g' h' : CohnGen m n}
    (hW : W.length + 1 = p) (hU : U.length + 1 = q)
    (hne : (∑ g : CohnGen m n, (P.ev x : CohnNF.Mod m n) (W ++ [g]) *
      ∑ h : CohnGen m n, (P.ev y : CohnNF.Mod m n) (h :: U) *
        (CohnNF.actw g [h]) [g', h']) ≠ 0) :
    ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) :=
  P.le_nfdeg_mul_of_coeff_ne_zero hW hU
    (by rw [P.ev_mul_coeff hm hn hxp hyq g' h' hW hU]; exact hne)

/-- **Case `ab`**: some top word of `x` ends in an `a` and some top word of `y` begins with a
`b`.  This is the case that uses `n ≥ 2`: when every `a` at the end of a top word of `x` has
second index `0`, the *direct* term vanishes for a target index `v ≠ 0` and the *correction*
term is the nonzero one. -/
theorem le_nfdeg_mul_ab (hm : 0 < m) (hn2 : 2 ≤ n) {x y : R} {p q : ℕ}
    (hxp : P.nfdeg x ≤ (p : WithBot ℕ)) (hyq : P.nfdeg y ≤ (q : WithBot ℕ))
    {W U : List (CohnGen m n)} {i : Fin m} {j₀ k : Fin n} {l : Fin m}
    (hW : W.length + 1 = p) (hU : U.length + 1 = q)
    (hA : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inl (i, j₀)]) ≠ 0)
    (hB : (P.ev y : CohnNF.Mod m n) (Sum.inr (k, l) :: U) ≠ 0) :
    ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
  have hn : 0 < n := by omega
  obtain ⟨z, hz⟩ : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, hn⟩, rfl⟩
  have caseA : ∀ (i' : Fin m) (j' k' : Fin n) (l' : Fin m), j' ≠ k' →
      (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inl (i', j')]) ≠ 0 →
      (P.ev y : CohnNF.Mod m n) (Sum.inr (k', l') :: U) ≠ 0 →
      ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
    intro i' j' k' l' hne hA' hB'
    refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inl (i', j'))
      (h' := Sum.inr (k', l')) hW hU ?_
    rw [CohnNF.sum_pair_ab _ _ i' j' k' l' z hz
      (fun hc => hne (Fin.ext (hc.1.trans hc.2.symm))), ite_eq_right hne, sub_zero]
    exact mul_ne_zero hA' hB'
  by_cases hjk : j₀ = k
  · rw [hjk] at hA
    by_cases hk0 : (k : ℕ) = 0
    · have hzk : z = k := Fin.ext (hz.trans hk0.symm)
      obtain ⟨v, hv⟩ : ∃ v : Fin n, (v : ℕ) ≠ 0 := ⟨⟨1, hn2⟩, by simp⟩
      by_cases hAv : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inl (i, v)]) = 0
      · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inl (i, v))
          (h' := Sum.inr (v, l)) hW hU ?_
        rw [CohnNF.sum_pair_ab _ _ i v v l z hz (fun hc => hv hc.1), ite_eq_left rfl, hAv,
          zero_mul, zero_sub, neg_ne_zero, hzk]
        exact mul_ne_zero hA hB
      · exact caseA i v k l (fun hc => hv (by rw [hc, hk0])) hAv hB
    · by_cases hAz : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inl (i, z)]) = 0
      · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inl (i, k))
          (h' := Sum.inr (k, l)) hW hU ?_
        rw [CohnNF.sum_pair_ab _ _ i k k l z hz (fun hc => hk0 hc.1), ite_eq_left rfl, hAz,
          zero_mul, sub_zero]
        exact mul_ne_zero hA hB
      · exact caseA i z k l (fun hc => hk0 (by rw [← hc, hz])) hAz hB
  · exact caseA i j₀ k l hjk hA hB

/-- **Case `ba`**: some top word of `x` ends in a `b` and some top word of `y` begins with an
`a`.  This is Cohn's use of "the normal form with respect to the suffix `μ`, `μ = 2, …, m`"
(Cohn 1966 p. 224), and the only place `m ≥ 2` is used. -/
theorem le_nfdeg_mul_ba (hm2 : 2 ≤ m) (hn : 0 < n) {x y : R} {p q : ℕ}
    (hxp : P.nfdeg x ≤ (p : WithBot ℕ)) (hyq : P.nfdeg y ≤ (q : WithBot ℕ))
    {W U : List (CohnGen m n)} {v : Fin n} {i₀ j : Fin m} {w : Fin n}
    (hW : W.length + 1 = p) (hU : U.length + 1 = q)
    (hA : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inr (v, i₀)]) ≠ 0)
    (hB : (P.ev y : CohnNF.Mod m n) (Sum.inl (j, w) :: U) ≠ 0) :
    ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
  have hm : 0 < m := by omega
  obtain ⟨y₀, hy₀⟩ : ∃ y₀ : Fin m, (y₀ : ℕ) = 0 := ⟨⟨0, hm⟩, rfl⟩
  have caseA : ∀ (v' : Fin n) (i' j' : Fin m) (w' : Fin n), i' ≠ j' →
      (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inr (v', i')]) ≠ 0 →
      (P.ev y : CohnNF.Mod m n) (Sum.inl (j', w') :: U) ≠ 0 →
      ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
    intro v' i' j' w' hne hA' hB'
    refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inr (v', i'))
      (h' := Sum.inl (j', w')) hW hU ?_
    rw [CohnNF.sum_pair_ba _ _ v' w' i' j' y₀ hy₀
      (fun hc => hne (Fin.ext (hc.1.trans hc.2.symm))), ite_eq_right hne, sub_zero]
    exact mul_ne_zero hA' hB'
  by_cases hij : i₀ = j
  · rw [hij] at hA
    by_cases hj0 : (j : ℕ) = 0
    · have hyj : y₀ = j := Fin.ext (hy₀.trans hj0.symm)
      obtain ⟨μ, hμ⟩ : ∃ μ : Fin m, (μ : ℕ) ≠ 0 := ⟨⟨1, hm2⟩, by simp⟩
      by_cases hAμ : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inr (v, μ)]) = 0
      · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inr (v, μ))
          (h' := Sum.inl (μ, w)) hW hU ?_
        rw [CohnNF.sum_pair_ba _ _ v w μ μ y₀ hy₀ (fun hc => hμ hc.1), ite_eq_left rfl, hAμ,
          zero_mul, zero_sub, neg_ne_zero, hyj]
        exact mul_ne_zero hA hB
      · exact caseA v μ j w (fun hc => hμ (by rw [hc, hj0])) hAμ hB
    · by_cases hAy : (P.ev x : CohnNF.Mod m n) (W ++ [Sum.inr (v, y₀)]) = 0
      · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inr (v, j))
          (h' := Sum.inl (j, w)) hW hU ?_
        rw [CohnNF.sum_pair_ba _ _ v w j j y₀ hy₀ (fun hc => hj0 hc.1), ite_eq_left rfl, hAy,
          zero_mul, sub_zero]
        exact mul_ne_zero hA hB
      · exact caseA v y₀ j w (fun hc => hj0 (by rw [← hc, hy₀])) hAy hB
  · exact caseA v i₀ j w hij hA hB

/-- The lower bound `deg (xy) ≥ deg x + deg y` in the main case, both degrees `≥ 1`. -/
theorem le_nfdeg_mul (hm2 : 2 ≤ m) (hmn : m ≤ n) {x y : R} {p q : ℕ}
    (hp : (p : WithBot ℕ) = P.nfdeg x) (hq : (q : WithBot ℕ) = P.nfdeg y)
    (hp1 : 1 ≤ p) (hq1 : 1 ≤ q) :
    ((p + q : ℕ) : WithBot ℕ) ≤ P.nfdeg (x * y) := by
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  have hn2 : 2 ≤ n := le_trans hm2 hmn
  have hxp : P.nfdeg x ≤ (p : WithBot ℕ) := le_of_eq hp.symm
  have hyq : P.nfdeg y ≤ (q : WithBot ℕ) := le_of_eq hq.symm
  obtain ⟨l₀, hl₀, hl₀len⟩ :=
    CohnNF.exists_mem_support_length_eq (t := (P.ev x : CohnNF.Mod m n)) hp.symm
  obtain ⟨u₀, hu₀, hu₀len⟩ :=
    CohnNF.exists_mem_support_length_eq (t := (P.ev y : CohnNF.Mod m n)) hq.symm
  obtain ⟨W, gT, rfl⟩ : ∃ W g, l₀ = W ++ [g] := by
    rcases List.eq_nil_or_concat l₀ with rfl | ⟨W, g, hWg⟩
    · simp only [List.length_nil] at hl₀len; omega
    · exact ⟨W, g, by rw [hWg, List.concat_eq_append]⟩
  obtain ⟨hS, U, rfl⟩ : ∃ h U, u₀ = h :: U := by
    rcases u₀ with _ | ⟨h, U⟩
    · simp only [List.length_nil] at hu₀len; omega
    · exact ⟨h, U, rfl⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hl₀len hu₀len
  have hW : W.length + 1 = p := by omega
  have hU : U.length + 1 = q := by omega
  have hA : (P.ev x : CohnNF.Mod m n) (W ++ [gT]) ≠ 0 := Finsupp.mem_support_iff.1 hl₀
  have hB : (P.ev y : CohnNF.Mod m n) (hS :: U) ≠ 0 := Finsupp.mem_support_iff.1 hu₀
  rcases gT with ⟨i, j⟩ | ⟨v, i⟩ <;> rcases hS with ⟨k, l⟩ | ⟨k, l⟩
  · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inl (i, j))
      (h' := Sum.inl (k, l)) hW hU ?_
    rw [CohnNF.sum_pair_aa]
    exact mul_ne_zero hA hB
  · exact P.le_nfdeg_mul_ab hm hn2 hxp hyq hW hU hA hB
  · exact P.le_nfdeg_mul_ba hm2 hn hxp hyq hW hU hA hB
  · refine P.le_nfdeg_mul_aux hm hn hxp hyq (g' := Sum.inr (v, i))
      (h' := Sum.inr (k, l)) hW hU ?_
    rw [CohnNF.sum_pair_bb]
    exact mul_ne_zero hA hB

theorem nfdeg_mul_of_nfdeg_left_zero (hm : 0 < m) (hn : 0 < n) {x : R} (hx0 : x ≠ 0)
    (hx : P.nfdeg x = ((0 : ℕ) : WithBot ℕ)) (y : R) : P.nfdeg (x * y) = P.nfdeg y := by
  have hsupp : (P.ev x : CohnNF.Mod m n).support ⊆ {[]} := by
    intro l hl
    simp only [Finset.mem_singleton]
    exact List.eq_nil_of_length_eq_zero
      (Nat.le_zero.1 (CohnNF.mdeg_le_iff.1 (le_of_eq hx) l hl))
  have hc0 : (P.ev x : CohnNF.Mod m n) [] ≠ 0 := by
    intro hc
    refine hx0 ((P.ev_eq_zero_iff hm hn).1 (ZeroMemClass.coe_eq_zero.1 (Finsupp.ext fun l => ?_)))
    by_cases hl : l ∈ (P.ev x : CohnNF.Mod m n).support
    · rw [Finset.mem_singleton.1 (hsupp hl)]; exact hc
    · exact Finsupp.notMem_support_iff.1 hl
  have hx1 : x = (P.ev x : CohnNF.Mod m n) [] • (1 : R) := by
    conv_lhs => rw [P.ev_eq_sum hm hn x]
    rw [Finset.sum_subset hsupp fun l _ hl => by
      rw [Finsupp.notMem_support_iff.1 hl, zero_smul], Finset.sum_singleton, P.mon_nil]
  rw [nfdeg, nfdeg]
  conv_lhs => rw [hx1]
  rw [smul_mul_assoc, one_mul, P.ev_zsmul, SetLike.val_smul]
  exact CohnNF.mdeg_smul hc0 _

theorem nfdeg_mul_of_nfdeg_right_zero (hm : 0 < m) (hn : 0 < n) {y : R} (hy0 : y ≠ 0)
    (hy : P.nfdeg y = ((0 : ℕ) : WithBot ℕ)) (x : R) : P.nfdeg (x * y) = P.nfdeg x := by
  have hsupp : (P.ev y : CohnNF.Mod m n).support ⊆ {[]} := by
    intro l hl
    simp only [Finset.mem_singleton]
    exact List.eq_nil_of_length_eq_zero
      (Nat.le_zero.1 (CohnNF.mdeg_le_iff.1 (le_of_eq hy) l hl))
  have hc0 : (P.ev y : CohnNF.Mod m n) [] ≠ 0 := by
    intro hc
    refine hy0 ((P.ev_eq_zero_iff hm hn).1 (ZeroMemClass.coe_eq_zero.1 (Finsupp.ext fun l => ?_)))
    by_cases hl : l ∈ (P.ev y : CohnNF.Mod m n).support
    · rw [Finset.mem_singleton.1 (hsupp hl)]; exact hc
    · exact Finsupp.notMem_support_iff.1 hl
  have hy1 : y = (P.ev y : CohnNF.Mod m n) [] • (1 : R) := by
    conv_lhs => rw [P.ev_eq_sum hm hn y]
    rw [Finset.sum_subset hsupp fun l _ hl => by
      rw [Finsupp.notMem_support_iff.1 hl, zero_smul], Finset.sum_singleton, P.mon_nil]
  rw [nfdeg, nfdeg]
  conv_lhs => rw [hy1]
  rw [mul_smul_comm, mul_one, P.ev_zsmul, SetLike.val_smul]
  exact CohnNF.mdeg_smul hc0 _

/-- **Cohn's Theorem 5.2, the `r = 1` case**: the normal-form degree is a *valuation* when
`2 ≤ m ≤ n`. -/
theorem nfdeg_mul (hm2 : 2 ≤ m) (hmn : m ≤ n) (x y : R) :
    P.nfdeg (x * y) = P.nfdeg x + P.nfdeg y := by
  have hm : 0 < m := by omega
  have hn : 0 < n := by omega
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_mul, P.nfdeg_zero, WithBot.bot_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [mul_zero, P.nfdeg_zero, WithBot.add_bot]
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : WithBot ℕ) = P.nfdeg x :=
    WithBot.ne_bot_iff_exists.1 fun hb => hx0 ((P.nfdeg_eq_bot_iff hm hn x).1 hb)
  obtain ⟨q, hq⟩ : ∃ q : ℕ, (q : WithBot ℕ) = P.nfdeg y :=
    WithBot.ne_bot_iff_exists.1 fun hb => hy0 ((P.nfdeg_eq_bot_iff hm hn y).1 hb)
  rcases Nat.eq_zero_or_pos p with rfl | hp1
  · rw [P.nfdeg_mul_of_nfdeg_left_zero hm hn hx0 hp.symm y, ← hp, Nat.cast_zero, zero_add]
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · rw [P.nfdeg_mul_of_nfdeg_right_zero hm hn hy0 hq.symm x, ← hq, Nat.cast_zero, add_zero]
  refine le_antisymm ?_ ?_
  · rw [← P.deg_eq_nfdeg hm hn, ← P.deg_eq_nfdeg hm hn, ← P.deg_eq_nfdeg hm hn]
    exact P.deg_mul_le x y
  · rw [← hp, ← hq, ← Nat.cast_add]
    exact P.le_nfdeg_mul hm2 hmn hp hq hp1 hq1


/-! ### Cohn's Theorem 5.2 and the domain corollary -/

/-- **Cohn's filtration of `V_{m,n}` is a valuation when `2 ≤ m ≤ n`.**

This is the `r = 1` case of the second half of Cohn's Theorem 5.2 (Cohn 1966 pp. 223–224,
the paragraph beginning "It remains to establish equality in (11)"): with `λ(V_{m,n}) = m ≥ 2`,
every one-element `v`-dependent set is strongly `v`-dependent, which by Cohn's Proposition 4.1
says exactly that `v` is a valuation.  Equivalently: the associated graded ring of `V_{m,n}`
for the length filtration, namely `ℤ⟨a, b⟩/(AB, BA)`, is an integral domain.

Concretely (`CohnPres.nfdeg_mul`): the degree of a normal form is additive, because the
associated graded ring `ℤ⟨a, b⟩/(AB, BA)` is a domain.  The junction coefficients are
`CohnNF.coeff_aa`, `CohnNF.coeff_bb`, `CohnNF.coeff_ab`, `CohnNF.coeff_ba`, and the four cases
are `CohnPres.le_nfdeg_mul`; `n ≥ 2` is used in the `ab` case and `m ≥ 2` in the `ba` case. -/
theorem deg_mul (hm : 2 ≤ m) (hmn : m ≤ n) (x y : R) : P.deg (x * y) = P.deg x + P.deg y := by
  have hm0 : 0 < m := by omega
  have hn0 : 0 < n := by omega
  rw [P.deg_eq_nfdeg hm0 hn0, P.deg_eq_nfdeg hm0 hn0, P.deg_eq_nfdeg hm0 hn0]
  exact P.nfdeg_mul hm hmn x y

/-- Cohn's dependence number of `V_{m,n}` is `> 1` when `2 ≤ m ≤ n`. -/
theorem hasNTermWeakAlgorithm_one [Nontrivial R] (hm : 2 ≤ m) (hmn : m ≤ n) :
    P.filtration.HasNTermWeakAlgorithm 1 :=
  Filtration.hasNTermWeakAlgorithm_one_of_deg_mul P.filtration fun x y => P.deg_mul hm hmn x y

include P in
/-- **Cohn 1966 Theorem 5.2, Corollary**: `V_{m,n}` is an integral domain for
`2 ≤ m ≤ n`. -/
theorem isDomain [Nontrivial R] (hm : 2 ≤ m) (hmn : m ≤ n) : IsDomain R :=
  Filtration.isDomain_of_oneTerm P.filtration (P.hasNTermWeakAlgorithm_one hm hmn)

end CohnPres



end DartLean
