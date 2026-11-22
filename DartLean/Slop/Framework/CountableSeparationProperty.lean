module

public import DartLean.Slop.FreeAlgebra.CohnPathAlgebra
public import Mathlib.Data.Set.Countable
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Order.Field.Basic

@[expose] public section

namespace DartLean
namespace CohnPath

/-! # Reachability, the Countable Separation Property, and the graphs `E_{F(X)}`

This file formalizes the graph-theoretic side of G. Abrams, J. P. Bell, K. M. Rangaswamy,
*On prime nonprimitive von Neumann regular algebras*, Trans. Amer. Math. Soc. **366** (2014)
2375–2392.
Nothing here mentions an algebra: these are pure statements about a directed graph
`E = (V, Edg, sr, rg)`, in the same `sr rg : Edg → V` presentation used by
`DartLean.Slop.FreeAlgebra.CohnPathAlgebra`.

## Main definitions

* `Reach sr rg u v` — ABR's `u ≥ v`: there is a directed path from `u` to `v` (paths of length
  `0` allowed, so `Reach` is reflexive and transitive).
* `HasCSP sr rg S` — ABR Definition 4.1, the **Countable Separation Property** for a set `S` of
  vertices: there is an at most countable set `C` of vertices such that every `w ∈ S` has
  `w ≥ v` for some `v ∈ C`.  (Note the orientation: the countable set is *downstream*.)
* `DownwardDirected sr rg` — ABR Definition 2.3(1): any two vertices have a common successor.
* `IsCycle`, `Acyclic`, `ConditionL` — ABR Definition 2.3(2).

## Main results

* `hasCSP_of_countable`, `hasCSP_mono`, `hasCSP_iUnion`, `not_hasCSP_sdiff_iUnion`,
  `exists_not_hasCSP_of_subset_iUnion` — Remark 4.2 and Remark 5.1(1)–(4).
* `hasCSP_iff_countable` — a **criterion**: if every vertex is reached by only countably many
  vertices, then `HasCSP S ↔ S.Countable`.  This is what collapses the entire CSP calculus to
  plain countability for the graphs below.
* `FinsetGraph.hasCSP_univ_iff` — ABR Proposition 4.4: `E_{F(X)}` has CSP iff `X` is at most
  countable; hence `FinsetGraph.not_hasCSP_univ`, the failure for uncountable `X`.
* `FinsetGraph.downwardDirected`, `FinsetGraph.acyclic`, `FinsetGraph.conditionL` — the two
  easy positive hypotheses of ABR Theorem 5.7 for these graphs.

## Orientation warning

ABR write `u ≥ v` when *there is a path from `u` to `v`*, i.e. `v` is downstream of `u`.  In
`E_{F(X)}` the edges run `A → A'` for `A ⊊ A'`, so `A ≥ B` holds exactly when `A ⊆ B`
(`FinsetGraph.reach_iff_subset`): the *bigger* finite sets are the *lower* ones.  Consequently
the CSP witness set `C` must consist of finite sets *containing* the members of `S`, and the
failure for uncountable `X` comes from a singleton `{x}` with `x` outside the (countable) union
of a countable `C`.
-/

universe uV uE

variable {V : Type uV} {Edg : Type uE}

/-! ### Reachability -/

/-- ABR's relation `u ≥ v`: there is a path in `E` with source `u` and range `v`.  Paths of
length `0` are allowed, so this is the reflexive–transitive closure of the edge relation. -/
def Reach (sr rg : Edg → V) (u v : V) : Prop :=
  ∃ l : List Edg, IsPath sr rg u l ∧ endp rg u l = v

@[refl] theorem Reach.refl (sr rg : Edg → V) (v : V) : Reach sr rg v v := ⟨[], trivial, rfl⟩

theorem Reach.trans {sr rg : Edg → V} {u v w : V} (h₁ : Reach sr rg u v)
    (h₂ : Reach sr rg v w) : Reach sr rg u w := by
  obtain ⟨l, hl, rfl⟩ := h₁
  obtain ⟨m, hm, rfl⟩ := h₂
  exact ⟨l ++ m, hl.append hm, endp_append rg u l m⟩

theorem Reach.of_edge (sr rg : Edg → V) (e : Edg) : Reach sr rg (sr e) (rg e) :=
  ⟨[e], ⟨rfl, trivial⟩, rfl⟩

theorem Reach.endp {sr rg : Edg → V} {v : V} {l : List Edg} (hl : IsPath sr rg v l) :
    Reach sr rg v (endp rg v l) := ⟨l, hl, rfl⟩

/-- `Reach` is the reflexive–transitive closure of the edge relation. -/
theorem reach_iff_reflTransGen {sr rg : Edg → V} {u v : V} :
    Reach sr rg u v ↔ Relation.ReflTransGen (fun a b => ∃ e : Edg, sr e = a ∧ rg e = b) u v := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l generalizing u with
    | nil => exact Relation.ReflTransGen.refl
    | cons e l ih =>
        obtain ⟨he, hl⟩ := hl
        exact Relation.ReflTransGen.head ⟨e, he, rfl⟩ (ih hl)
  · intro h
    induction h with
    | refl => exact (Reach.refl _ _ _)
    | tail _ hstep ih =>
        obtain ⟨e, he, rfl⟩ := hstep
        exact ih.trans (he ▸ Reach.of_edge sr rg e)

/-! ### The Countable Separation Property -/

/-- **ABR Definition 4.1.**  A set `S` of vertices has the *Countable Separation Property* if
there is an at most countable set `C` of vertices such that every `w ∈ S` satisfies `w ≥ v` for
some `v ∈ C`. -/
def HasCSP (sr rg : Edg → V) (S : Set V) : Prop :=
  ∃ C : Set V, C.Countable ∧ ∀ w ∈ S, ∃ v ∈ C, Reach sr rg w v

variable {sr rg : Edg → V}

/-- A countable set of vertices has CSP: separate it by itself. -/
theorem hasCSP_of_countable {S : Set V} (hS : S.Countable) : HasCSP sr rg S :=
  ⟨S, hS, fun w hw => ⟨w, hw, (Reach.refl _ _ _)⟩⟩

/-- **ABR Remark 4.2.**  If the vertex set is at most countable, every set of vertices has CSP. -/
theorem hasCSP_of_countable_vertices [Countable V] (S : Set V) : HasCSP sr rg S :=
  hasCSP_of_countable S.to_countable

/-- **ABR Remark 5.1(1).**  CSP is inherited by subsets. -/
theorem hasCSP_mono {S T : Set V} (hST : S ⊆ T) (hT : HasCSP sr rg T) : HasCSP sr rg S := by
  obtain ⟨C, hC, hsep⟩ := hT
  exact ⟨C, hC, fun w hw => hsep w (hST hw)⟩

/-- **ABR Remark 5.1(3).**  A countable union of sets with CSP has CSP. -/
theorem hasCSP_iUnion {ι : Type*} [Countable ι] {S : ι → Set V}
    (hS : ∀ i, HasCSP sr rg (S i)) : HasCSP sr rg (⋃ i, S i) := by
  choose C hC hsep using hS
  refine ⟨⋃ i, C i, Set.countable_iUnion hC, ?_⟩
  rintro w hw
  obtain ⟨_, ⟨i, rfl⟩, hwi⟩ := hw
  obtain ⟨v, hv, hvr⟩ := hsep i w hwi
  exact ⟨v, Set.mem_iUnion.2 ⟨i, hv⟩, hvr⟩

/-- **ABR Remark 5.1(4).**  If a set without CSP is covered by countably many sets, one of the
covering sets fails CSP. -/
theorem exists_not_hasCSP_of_subset_iUnion {ι : Type*} [Countable ι] {S : Set V} {X : ι → Set V}
    (hsub : S ⊆ ⋃ i, X i) (hS : ¬ HasCSP sr rg S) : ∃ i, ¬ HasCSP sr rg (X i) := by
  by_contra h
  push Not at h
  exact hS (hasCSP_mono hsub (hasCSP_iUnion h))

/-- A finite union version of Remark 5.1(4), which is the form used in ABR Proposition 5.4. -/
theorem exists_not_hasCSP_of_subset_iUnion_finite {ι : Type*} [Finite ι] {S : Set V}
    {X : ι → Set V} (hsub : S ⊆ ⋃ i, X i) (hS : ¬ HasCSP sr rg S) :
    ∃ i, ¬ HasCSP sr rg (X i) :=
  have : Countable ι := inferInstance
  exists_not_hasCSP_of_subset_iUnion hsub hS

/-- **ABR Remark 5.1(2).**  Removing countably many CSP subsets from a set without CSP leaves a
set without CSP. -/
theorem not_hasCSP_sdiff_iUnion {ι : Type*} [Countable ι] {S : Set V} {T : ι → Set V}
    (hS : ¬ HasCSP sr rg S) (hT : ∀ i, HasCSP sr rg (T i)) :
    ¬ HasCSP sr rg (S \ ⋃ i, T i) := by
  intro hdiff
  refine hS (hasCSP_mono (T := (S \ ⋃ i, T i) ∪ ⋃ i, T i) ?_ ?_)
  · intro w hw
    by_cases h : w ∈ ⋃ i, T i
    · exact Or.inr h
    · exact Or.inl ⟨hw, h⟩
  · have : ((S \ ⋃ i, T i) ∪ ⋃ i, T i) = ⋃ b : Option ι, b.elim (S \ ⋃ i, T i) T := by
      ext w
      simp only [Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (h | h)
        · exact ⟨none, h⟩
        · obtain ⟨i, hi⟩ := h
          exact ⟨some i, hi⟩
      · rintro ⟨(_ | i), h⟩
        · exact Or.inl h
        · exact Or.inr ⟨i, h⟩
    rw [this]
    exact hasCSP_iUnion (fun b => by cases b with
      | none => exact hdiff
      | some i => exact hT i)

/-- **The collapse criterion.**  If every vertex is reached by at most countably many vertices,
then CSP is *equivalent* to countability.  (For `E_{F(X)}` the set of vertices reaching a given
vertex is even finite, so this applies.) -/
theorem hasCSP_iff_countable (hfin : ∀ v : V, {w : V | Reach sr rg w v}.Countable) (S : Set V) :
    HasCSP sr rg S ↔ S.Countable := by
  refine ⟨?_, hasCSP_of_countable⟩
  rintro ⟨C, hC, hsep⟩
  refine Set.Countable.mono (fun w hw => ?_)
    (Set.Countable.biUnion hC (fun v _ => hfin v))
  obtain ⟨v, hv, hvr⟩ := hsep w hw
  exact Set.mem_biUnion hv hvr

/-! ### Downward directedness and Condition (L) -/

/-- **ABR Definition 2.3(1).**  Every pair of vertices has a common successor. -/
def DownwardDirected (sr rg : Edg → V) : Prop :=
  ∀ u v : V, ∃ w : V, Reach sr rg u w ∧ Reach sr rg v w

/-- A *cycle* based at `v`: a nonempty closed path whose edges have pairwise distinct sources. -/
def IsCycle (sr rg : Edg → V) (v : V) (l : List Edg) : Prop :=
  l ≠ [] ∧ IsPath sr rg v l ∧ endp rg v l = v ∧ (l.map sr).Nodup

/-- A graph is *acyclic* if it has no cycles. -/
def Acyclic (sr rg : Edg → V) : Prop := ∀ (v : V) (l : List Edg), ¬ IsCycle sr rg v l

/-- **ABR Definition 2.3(2).**  Condition (L): every cycle has an exit, i.e. an edge emitted by
one of its vertices which is not itself an edge of the cycle. -/
def ConditionL (sr rg : Edg → V) : Prop :=
  ∀ (v : V) (l : List Edg), IsCycle sr rg v l → ∃ e : Edg, (∃ f ∈ l, sr e = sr f) ∧ e ∉ l

/-- An acyclic graph satisfies Condition (L) vacuously. -/
theorem ConditionL.of_acyclic (h : Acyclic sr rg) : ConditionL sr rg :=
  fun v l hc => absurd hc (h v l)

end CohnPath

/-! ## The graphs `E_{F(X)}` of ABR Definition 4.3 -/

namespace FinsetGraph

open CohnPath

variable (X : Type*)

/-- `F(X)`, the nonempty finite subsets of `X`: the vertices of ABR's graph `E_{F(X)}`.
Definitionally the same type as `DartLean.Vert189` when `X = ℝ`. -/
abbrev FVert : Type _ := {s : Finset X // s.Nonempty}

/-- An edge of `E_{F(X)}`: a strict inclusion `A ⊊ A'` of nonempty finite subsets of `X`.
Definitionally the same type as `DartLean.Edge189` when `X = ℝ`. -/
abbrev FEdge : Type _ := {p : FVert X × FVert X // (p.1.val : Finset X) ⊂ p.2.val}

variable {X}

/-- The source of an edge of `E_{F(X)}`. -/
def fsrc (e : FEdge X) : FVert X := e.val.1

/-- The range of an edge of `E_{F(X)}`. -/
def frng (e : FEdge X) : FVert X := e.val.2

theorem fsrc_ssubset_frng (e : FEdge X) : ((fsrc e).val : Finset X) ⊂ (frng e).val := e.property

theorem fvert_ext {u v : FVert X} (h : (u.val : Finset X) = v.val) : u = v := Subtype.ext h

/-- **Reachability in `E_{F(X)}` is inclusion.**  `A ≥ B` iff `A ⊆ B`: edges only enlarge a
vertex, and a single edge realises any strict inclusion. -/
theorem reach_iff_subset {u v : FVert X} :
    Reach (fsrc (X := X)) frng u v ↔ (u.val : Finset X) ⊆ v.val := by
  constructor
  · rintro ⟨l, hl, rfl⟩
    induction l generalizing u with
    | nil => simp
    | cons e l ih =>
        obtain ⟨rfl, hl⟩ := hl
        exact (fsrc_ssubset_frng e).subset.trans (ih hl)
  · intro hsub
    by_cases h : (u.val : Finset X) = v.val
    · exact fvert_ext h ▸ (Reach.refl _ _ _)
    · exact Reach.of_edge (sr := fsrc (X := X)) (rg := frng) ⟨(u, v), ⟨hsub, fun hc => h (hsub.antisymm hc)⟩⟩

/-- Only finitely many vertices reach a given vertex of `E_{F(X)}`: they are the nonempty
subsets of it. -/
theorem finite_reach_to (v : FVert X) :
    {w : FVert X | Reach (fsrc (X := X)) frng w v}.Finite := by
  classical
  have hinj : Set.InjOn (fun w : FVert X => (w.val : Finset X))
      {w : FVert X | Reach (fsrc (X := X)) frng w v} := fun a _ b _ h => fvert_ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine Set.Finite.subset (v.val.powerset : Finset (Finset X)).finite_toSet ?_
  rintro _ ⟨w, hw, rfl⟩
  exact Finset.mem_powerset.2 (reach_iff_subset.1 hw)

/-- **CSP for `E_{F(X)}` is plain countability.** -/
theorem hasCSP_iff_countable' (S : Set (FVert X)) :
    HasCSP (fsrc (X := X)) frng S ↔ S.Countable :=
  hasCSP_iff_countable (fun v => (finite_reach_to v).countable) S

/-- The singleton vertices give an injection `X → F(X)`. -/
theorem singleton_injective : Function.Injective (fun x : X => (⟨{x}, ⟨x, by simp⟩⟩ : FVert X)) := by
  intro a b hab
  have : ({a} : Finset X) = {b} := congrArg Subtype.val hab
  simpa using this

theorem countable_fvert_iff : Countable (FVert X) ↔ Countable X := by
  classical
  constructor
  · exact fun _ => Function.Injective.countable singleton_injective
  · intro _
    have : Countable (Finset X) := inferInstance
    exact Subtype.countable

/-- **ABR Proposition 4.4.**  `E_{F(X)}` has the Countable Separation Property if and only if `X`
is at most countable. -/
theorem hasCSP_univ_iff : HasCSP (fsrc (X := X)) frng Set.univ ↔ Countable X := by
  rw [hasCSP_iff_countable', Set.countable_univ_iff, countable_fvert_iff]

/-- For uncountable `X`, the vertex set `F(X)` is uncountable. -/
theorem not_countable_univ [Uncountable X] : ¬ (Set.univ : Set (FVert X)).Countable := by
  rw [Set.countable_univ_iff, countable_fvert_iff]
  exact not_countable_iff.2 inferInstance

/-- **The failure of CSP for uncountable `X`.**  Given a countable set `C` of vertices, the union
of its members is a countable subset of `X`; any `x` outside it gives a vertex `{x}` which
reaches no member of `C`, since `{x} ≥ A` forces `x ∈ A`. -/
theorem not_hasCSP_univ [Uncountable X] : ¬ HasCSP (fsrc (X := X)) frng Set.univ := by
  rw [hasCSP_univ_iff]
  exact not_countable_iff.2 inferInstance

/-- Along a path the vertex only grows. -/
theorem subset_endp {u : FVert X} {l : List (FEdge X)} (hl : IsPath (fsrc (X := X)) frng u l) :
    ((u.val : Finset X)) ⊆ ((endp frng u l).val : Finset X) :=
  reach_iff_subset.1 (Reach.endp hl)

/-- A nonempty path strictly enlarges its source, so `E_{F(X)}` is acyclic. -/
theorem card_lt_of_ne_nil {u : FVert X} {l : List (FEdge X)}
    (hl : IsPath (fsrc (X := X)) frng u l) (hne : l ≠ []) :
    ((u.val : Finset X)).card < (((endp frng u l).val : Finset X)).card := by
  match l, hne with
  | e :: l, _ =>
      obtain ⟨rfl, hl⟩ := hl
      have h1 : ((fsrc e).val : Finset X).card < ((frng e).val : Finset X).card :=
        Finset.card_lt_card (fsrc_ssubset_frng e)
      have h2 := Finset.card_le_card (subset_endp hl)
      simpa using lt_of_lt_of_le h1 h2

/-- **`E_{F(X)}` is acyclic**: a path with an edge strictly increases the cardinality of its
vertex, so it cannot return to its source. -/
theorem acyclic : Acyclic (fsrc (X := X)) frng := by
  rintro v l ⟨hne, hl, hend, -⟩
  exact absurd (hend ▸ card_lt_of_ne_nil hl hne) (lt_irrefl _)

/-- **`E_{F(X)}` satisfies Condition (L)**, vacuously. -/
theorem conditionL : ConditionL (fsrc (X := X)) frng := ConditionL.of_acyclic acyclic

/-- **`E_{F(X)}` is downward directed**: `A ∪ B` is a common successor of `A` and `B`. -/
theorem downwardDirected : DownwardDirected (fsrc (X := X)) frng := by
  classical
  intro u v
  refine ⟨⟨u.val ∪ v.val, ?_⟩, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := u.property
    exact ⟨x, Finset.mem_union_left _ hx⟩
  · exact reach_iff_subset.2 Finset.subset_union_left
  · exact reach_iff_subset.2 Finset.subset_union_right

end FinsetGraph

end DartLean
