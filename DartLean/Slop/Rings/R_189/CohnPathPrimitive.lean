module

public import DartLean.Slop.Rings.R_189.CohnPathIdeal
public import DartLean.Slop.Radicals.PrimitiveRing

@[expose] public section

namespace DartLean
namespace CohnPath

/-! # ABR Proposition 5.4, in the form needed for `RING_000189`

This file carries out the combinatorial heart of §5 of G. Abrams, J. P. Bell, K. M. Rangaswamy,
*On prime nonprimitive von Neumann regular algebras*, Trans. Amer. Math. Soc. **366** (2014)
2375–2392: the recursive construction, driven by a choice function into `[d]²`, that produces a
pair of vertices whose associated ideal elements multiply to zero.

## Simplification used here

ABR run the whole argument with "does not have the Countable Separation Property" in place of
"is uncountable".  For a graph in which **every vertex is reached by only countably many
vertices** the two notions coincide (`hasCSP_iff_countable`), and that is the situation for
`E_{F(X)}`: the vertices reaching `A` are exactly the nonempty subsets of `A`, a finite set.  So
the hypothesis below is stated as plain uncountability, and Remark 5.1(1)–(5) collapse to
elementary facts about countable sets.

## Statement

`exists_pair_unrelated` is Proposition 5.4 with ABR's conclusion weakened from "`Z(S,v)` fails
CSP" to "`Z(S,v)` is nonempty", which is all Proposition 5.6 uses.  It is stated purely
combinatorially: `Rel v w` stands for `x_v x_w ≠ 0`, and the only input from the algebra is
`hRel`, which says that `x_v x_w ≠ 0` forces one of the finitely many ghost paths `b_{i,v}` to be
prefix-comparable with one of the paths `a_{j,w}`.

## Proof

Assume no such pair.  For an uncountable `T ⊆ S` and `v ∈ T`, all but a countable part of `T`
(namely, the vertices reaching one of the `d` vertices `r(b_{i,v})`) lies in one of the `d²` sets
`linkedSet T v i j`, so one of them is uncountable; a second pigeonhole gives a pair `(i, j)` for
which *uncountably many* `v ∈ T` have `linkedSet T v i j` uncountable.  Iterating produces
`S = S₀ ⊇ S₁ ⊇ ⋯`, none countable, with a recorded path `βₖ` of length `n (i_k)` that is an
initial subpath of `a_{j_k, w}` for every `w ∈ S_{k+1}`.  Two of the first `d² + 1` stages share
the same `(i, j)`; the equal-length prefixes of a common path then coincide, forcing
`b_{i,v} = β_f` for uncountably many `v`, all of which reach `r(β_f)` — but only countably many
vertices do.
-/

universe uV uE

variable {V : Type uV} {Edg : Type uE}

/-- The set of `w ∈ T` whose `j`-th path *extends* the `i`-th ghost path of `v`: both start at the
same vertex and the edge list of `b_{i,v}` is an initial segment of that of `a_{j,w}`.  This is
ABR's `Sₙ(v)`. -/
def linkedSet {d : ℕ} (pa pb : V → Fin d → V × List Edg) (T : Set V) (v : V) (i j : Fin d) :
    Set V :=
  {w ∈ T | (pb v i).1 = (pa w j).1 ∧ (pb v i).2 <+: (pa w j).2}

theorem linkedSet_subset {d : ℕ} {pa pb : V → Fin d → V × List Edg} {T : Set V} {v : V}
    {i j : Fin d} : linkedSet pa pb T v i j ⊆ T := fun _ hw => hw.1

variable {sr rg : Edg → V}

/-- **ABR Proposition 5.4** (with "does not have CSP" replaced by "is uncountable", and the
conclusion weakened to nonemptiness of `Z(S, v)`).

`S` is an uncountable set of vertices; to each `v ∈ S` are attached `d` pairs of paths
`(a_{i,v}, b_{i,v})` such that the length of `b_{i,v}` depends only on `i`, and such that
`v ≥ r(b_{i,v})`.  `Rel v w` abbreviates "`x_v x_w ≠ 0`", and `hRel` is the algebraic input: if
`x_v x_w ≠ 0` then for some `(i, j)` either `b_{i,v}` is an initial subpath of `a_{j,w}`, or
`w ≥ r(b_{i,v})` (which is what `a_{j,w}` being an initial subpath of `b_{i,v}` gives, combined
with `w ≥ r(a_{j,w})`).

The conclusion is that some pair `v, w ∈ S` has `¬ Rel v w`. -/
theorem exists_pair_unrelated
    (hcnt : ∀ x : V, {w : V | Reach sr rg w x}.Countable)
    {S : Set V} (hS : ¬ S.Countable)
    {d : ℕ} (n : Fin d → ℕ) (pa pb : V → Fin d → V × List Edg)
    (hlen : ∀ v ∈ S, ∀ i, (pb v i).2.length = n i)
    (hreach : ∀ v ∈ S, ∀ i, Reach sr rg v (endp rg (pb v i).1 (pb v i).2))
    (Rel : V → V → Prop)
    (hRel : ∀ v ∈ S, ∀ w ∈ S, Rel v w → ∃ i j : Fin d,
        ((pb v i).1 = (pa w j).1 ∧ (pb v i).2 <+: (pa w j).2)
        ∨ Reach sr rg w (endp rg (pb v i).1 (pb v i).2)) :
    ∃ v ∈ S, ∃ w ∈ S, ¬ Rel v w := by
  classical
  by_contra hcon
  push Not at hcon
  -- Step 1.  For every uncountable `T ⊆ S` there is a pair `(i, j)` and a vertex `v ∈ T` such
  -- that `linkedSet T v i j` is uncountable *and* the set of all such `v` is uncountable.
  have key : ∀ T : {T : Set V // T ⊆ S ∧ ¬ T.Countable}, ∃ (i j : Fin d) (v : V),
      v ∈ T.val ∧ ¬ (linkedSet pa pb T.val v i j).Countable ∧
        ¬ {v' ∈ T.val | ¬ (linkedSet pa pb T.val v' i j).Countable}.Countable := by
    rintro ⟨T, hTS, hT⟩
    -- (a) For each `v ∈ T` some `(i, j)` has `linkedSet T v i j` uncountable: otherwise `T` is
    -- covered by finitely many countable sets — the `linkedSet`s, and the sets of vertices
    -- reaching one of the `d` vertices `r(b_{i,v})`.
    have step : ∀ v ∈ T, ∃ i j : Fin d, ¬ (linkedSet pa pb T v i j).Countable := by
      intro v hv
      by_contra hall
      push Not at hall
      refine hT (Set.Countable.mono (s₂ :=
        (⋃ i : Fin d, ⋃ j : Fin d, linkedSet pa pb T v i j) ∪
          (⋃ i : Fin d, {w : V | Reach sr rg w (endp rg (pb v i).1 (pb v i).2)})) ?_ ?_)
      · intro w hw
        obtain ⟨i, j, hij⟩ := hRel v (hTS hv) w (hTS hw) (hcon v (hTS hv) w (hTS hw))
        rcases hij with hij | hij
        · exact Or.inl (Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨hw, hij⟩⟩⟩)
        · exact Or.inr (Set.mem_iUnion.2 ⟨i, hij⟩)
      · exact Set.Countable.union
          (Set.countable_iUnion fun i => Set.countable_iUnion fun j => hall i j)
          (Set.countable_iUnion fun i => hcnt _)
    -- (b) Finitely many pairs `(i, j)`, so one of them works for uncountably many `v`.
    have cover : T ⊆ ⋃ i : Fin d, ⋃ j : Fin d,
        {v' ∈ T | ¬ (linkedSet pa pb T v' i j).Countable} := by
      intro v hv
      obtain ⟨i, j, hij⟩ := step v hv
      exact Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, ⟨hv, hij⟩⟩⟩
    have keyB : ∃ i j : Fin d,
        ¬ {v' ∈ T | ¬ (linkedSet pa pb T v' i j).Countable}.Countable := by
      by_contra hno
      push Not at hno
      exact hT (Set.Countable.mono cover
        (Set.countable_iUnion fun i => Set.countable_iUnion fun j => hno i j))
    obtain ⟨i, j, hij⟩ := keyB
    obtain ⟨v, hv, hvunc⟩ : ∃ v, v ∈ T ∧ ¬ (linkedSet pa pb T v i j).Countable := by
      by_contra hempty
      push Not at hempty
      refine hij (Set.Countable.mono (s₂ := (∅ : Set V)) ?_ Set.countable_empty)
      rintro v' ⟨h1, h2⟩
      exact absurd (hempty v' h1) h2
    exact ⟨i, j, v, hv, hvunc, hij⟩
  choose I J vv hvmem hlink huncU using key
  -- Step 2.  The recursion `S = S₀ ⊇ S₁ ⊇ ⋯`, none of the `Sₖ` countable.
  let nxt : {T : Set V // T ⊆ S ∧ ¬ T.Countable} → {T : Set V // T ⊆ S ∧ ¬ T.Countable} :=
    fun T => ⟨linkedSet pa pb T.val (vv T) (I T) (J T),
      fun _ hw => T.property.1 (linkedSet_subset hw), hlink T⟩
  let stg : ℕ → {T : Set V // T ⊆ S ∧ ¬ T.Countable} :=
    fun k => nxt^[k] ⟨S, subset_rfl, hS⟩
  have hstg_succ : ∀ k, stg (k + 1) = nxt (stg k) :=
    fun k => Function.iterate_succ_apply' nxt k _
  have hstep_sub : ∀ k, (stg (k + 1)).val ⊆ (stg k).val := by
    intro k w hw
    rw [hstg_succ] at hw
    exact linkedSet_subset hw
  have hmono : ∀ k l : ℕ, k ≤ l → (stg l).val ⊆ (stg k).val := by
    intro k l hkl
    induction hkl with
    | refl => exact subset_rfl
    | step _ ih => exact (hstep_sub _).trans ih
  have hpref : ∀ (k : ℕ), ∀ w ∈ (stg (k + 1)).val,
      (pb (vv (stg k)) (I (stg k))).1 = (pa w (J (stg k))).1 ∧
        (pb (vv (stg k)) (I (stg k))).2 <+: (pa w (J (stg k))).2 := by
    intro k w hw
    rw [hstg_succ] at hw
    exact hw.2
  -- Step 3.  Two of the first `d² + 1` stages carry the same pair `(i, j)`.
  obtain ⟨p, q, hpq, hpair0⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (d * d + 1) => (I (stg k.val), J (stg k.val)))
      (by simp)
  obtain ⟨f, g, hlt, hpair⟩ : ∃ f g : ℕ, f < g ∧
      (I (stg f), J (stg f)) = (I (stg g), J (stg g)) := by
    rcases lt_or_gt_of_ne (fun h => hpq (Fin.ext h)) with h | h
    · exact ⟨p.val, q.val, h, hpair0⟩
    · exact ⟨q.val, p.val, h, hpair0.symm⟩
  have hIeq : I (stg f) = I (stg g) := congrArg Prod.fst hpair
  have hJeq : J (stg f) = J (stg g) := congrArg Prod.snd hpair
  -- Step 4.  Uncountably many `v ∈ Sg` have `b_{i,v} = β_f`, hence all reach `r(β_f)`.
  refine huncU (stg g) (Set.Countable.mono (s₂ :=
    {v : V | Reach sr rg v (endp rg (pb (vv (stg f)) (I (stg f))).1
      (pb (vv (stg f)) (I (stg f))).2)}) ?_ (hcnt _))
  rintro v ⟨hvg, hvunc⟩
  obtain ⟨w, hwg, hsrc, hprefix⟩ :
      ∃ w, w ∈ (stg g).val ∧ (pb v (I (stg g))).1 = (pa w (J (stg g))).1 ∧
        (pb v (I (stg g))).2 <+: (pa w (J (stg g))).2 := by
    by_contra hempty
    push Not at hempty
    refine hvunc (Set.Countable.mono (s₂ := (∅ : Set V)) ?_ Set.countable_empty)
    rintro w ⟨h1, h2, h3⟩
    exact absurd h3 (hempty w h1 h2)
  have hwf : w ∈ (stg (f + 1)).val := hmono (f + 1) g hlt hwg
  obtain ⟨hsrc', hprefix'⟩ := hpref f w hwf
  have hvS : v ∈ S := (stg g).property.1 hvg
  have hvvS : vv (stg f) ∈ S := (stg f).property.1 (hvmem (stg f))
  have hJ : (pa w (J (stg f))).2 = (pa w (J (stg g))).2 := by rw [hJeq]
  have hlen_eq : (pb v (I (stg g))).2.length = (pb (vv (stg f)) (I (stg f))).2.length := by
    rw [hlen v hvS, hlen _ hvvS, hIeq]
  have heq2 : (pb v (I (stg g))).2 = (pb (vv (stg f)) (I (stg f))).2 := by
    rw [List.prefix_iff_eq_take.1 hprefix, List.prefix_iff_eq_take.1 hprefix', hJ, hlen_eq]
  have heq1 : (pb v (I (stg g))).1 = (pb (vv (stg f)) (I (stg f))).1 := by
    rw [hsrc, hsrc', hJeq]
  have hreach' := hreach v hvS (I (stg g))
  rw [heq1, heq2] at hreach'
  exact hreach'

/-! ### A spanning-set lemma with `ℕ`-indexed data

`Submodule.mem_span_set'` produces a sum indexed by `Fin n` with `n` depending on the element.
Since the argument below has to compare the data attached to *different* vertices, it is much
more convenient to have everything indexed by `ℕ`, with a junk value outside the range. -/

/-- A `ℕ`-indexed version of `Submodule.mem_span_set'`: an element of a span is a finite sum
`∑_{i < D} f i • g i` with all `g i` in the spanning set, where `f` and `g` are total functions
on `ℕ` (a junk element `z₀` of the spanning set is used outside the range). -/
theorem mem_span_range_sum {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {m : M} {s : Set M} {z₀ : M} (hz₀ : z₀ ∈ s) (h : m ∈ Submodule.span R s) :
    ∃ (D : ℕ) (f : ℕ → R) (g : ℕ → M), (∀ i, g i ∈ s) ∧
      ∑ i ∈ Finset.range D, f i • g i = m := by
  classical
  obtain ⟨D, f, gg, hsum⟩ := Submodule.mem_span_set'.1 h
  refine ⟨D, fun i => if hi : i < D then f ⟨i, hi⟩ else 0,
    fun i => if hi : i < D then (gg ⟨i, hi⟩ : M) else z₀, ?_, ?_⟩
  · intro i
    by_cases hi : i < D
    · simpa only [hi, ↓reduceDIte] using (gg ⟨i, hi⟩).property
    · simpa only [hi, ↓reduceDIte] using hz₀
  · rw [← hsum, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

/-! ### ABR Proposition 5.6 for a unital Cohn presentation -/

universe uK uA

variable {A : Type uA} [Ring A] {K : Type uK} [CommRing K] [Algebra K A]

/-- **ABR Proposition 5.6**, for a graph whose vertex set is uncountable while every vertex is
reached by only countably many vertices, and for an algebra presented by a Cuntz–Krieger system
with nonzero vertex idempotents.

(For `E_{F(X)}` with `X` uncountable, `L̃_K(E)` *is* such an algebra — every vertex is an infinite
emitter, so `(CK2)` is vacuous and the Leavitt path algebra's unitization coincides with the
unital Cohn path algebra.  Compare `DartLean.Slop.Rings.R_189.Basis`.)

The proof is ABR's: a maximal left ideal `m` with zero core is comaximal with the ideal generated
by every vertex, giving elements `y_v ∈ A v A` with `1 - y_v ∈ m`; `reachSpan` (ABR Lemma 5.5)
puts each `y_v` in standard form with `v ≥ r(b_{i,v})`; the countably many possible "shapes"
`(d, (n_i))` cannot all give countable sets of vertices, so `exists_pair_unrelated` (ABR
Proposition 5.4) applies and returns `v, w` with `y_v y_w = 0`; ABR Lemma 5.2 then forces
`m = A`. -/
theorem not_left_primitive_of_uncountable
    (S : CKSys A sr rg)
    (hgen : Algebra.adjoin K (Set.range S.pv ∪ Set.range S.pe ∪ Set.range S.ps) = ⊤)
    (hcnt : ∀ x : V, {w : V | Reach sr rg w x}.Countable)
    (huniv : ¬ (Set.univ : Set V).Countable)
    (hpv : ∀ v : V, S.pv v ≠ 0) :
    ¬ P_74.left A := by
  classical
  rintro hprim
  obtain ⟨m, hm, hcore⟩ := PrimitiveRing.exists_isMaximal_core_eq_bot hprim
  -- **Step A.**  For every vertex `v` an element `y v` of the ideal `A v A` with `1 - y v ∈ m`.
  have hy : ∀ v : V, ∃ z : A, z ∈ CKSys.reachSpan K S v ∧ 1 - z ∈ m := by
    intro v
    obtain ⟨t, ht⟩ := hcore (S.pv v) (hpv v)
    have hlt : m < m ⊔ (Submodule.span A {S.pv v * t} : Ideal A) := by
      refine lt_of_le_of_ne le_sup_left ?_
      intro heq
      apply ht
      rw [heq]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have htop : m ⊔ (Submodule.span A {S.pv v * t} : Ideal A) = ⊤ :=
      (Ideal.isMaximal_def.mp hm).2 _ hlt
    have h1 : (1 : A) ∈ m ⊔ (Submodule.span A {S.pv v * t} : Ideal A) := by
      rw [htop]; trivial
    obtain ⟨μ, hμ, ζ, hζ, hsum⟩ := Submodule.mem_sup.1 h1
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hζ
    refine ⟨r • (S.pv v * t), ?_, ?_⟩
    · rw [smul_eq_mul, ← mul_assoc]
      exact S.mem_reachSpan hgen v r t
    · rw [← hsum]; simpa using hμ
  choose y hyspan hym using hy
  -- **Step B.**  Standard form (ABR Lemma 5.5) for each `y v`, indexed by `ℕ`.
  have hpres : ∀ v : V, ∃ (D : ℕ) (cc : ℕ → K) (zz : ℕ → PairIdx sr rg),
      (∀ i, Reach sr rg v (endp rg (zz i).v (zz i).l)) ∧
      ∑ i ∈ Finset.range D,
        cc i • (S.pth (zz i).v (zz i).l * S.pths (zz i).u (zz i).k) = y v := by
    intro v
    obtain ⟨D, f, g, hgmem, hgsum⟩ :=
      mem_span_range_sum (R := K)
        (s := {a : A | ∃ x : PairIdx sr rg, Reach sr rg v (endp rg x.v x.l) ∧
          a = S.pth x.v x.l * S.pths x.u x.k})
        (z₀ := S.pth v [] * S.pths v [])
        ⟨⟨v, [], v, [], trivial, trivial, rfl⟩, (Reach.refl _ _ _), rfl⟩ (hyspan v)
    choose zz hzz1 hzz2 using hgmem
    refine ⟨D, f, zz, hzz1, ?_⟩
    rw [← hgsum]
    exact Finset.sum_congr rfl fun i _ => by rw [hzz2 i]
  choose D cc zz hzzreach hzzsum using hpres
  -- **Step C.**  Countably many shapes, so one of them occurs for uncountably many vertices.
  set typ : V → List ℕ := fun v => (List.range (D v)).map (fun i => (zz v i).k.length) with htyp
  obtain ⟨γ, hγ⟩ : ∃ γ : List ℕ, ¬ {v : V | typ v = γ}.Countable := by
    by_contra hall
    push Not at hall
    refine huniv (Set.Countable.mono (s₂ := ⋃ γ : List ℕ, {v : V | typ v = γ}) ?_
      (Set.countable_iUnion hall))
    intro v _
    exact Set.mem_iUnion.2 ⟨typ v, rfl⟩
  obtain ⟨v₀, hv₀⟩ : {v : V | typ v = γ}.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hγ (hemp ▸ Set.countable_empty)
  have hDeq : ∀ v ∈ {v : V | typ v = γ}, D v = D v₀ := by
    intro v hv
    have h1 : (typ v).length = (typ v₀).length := by rw [(hv : typ v = γ), (hv₀ : typ v₀ = γ)]
    simpa [htyp] using h1
  -- **Step D.**  The algebraic input to Proposition 5.4: if `y v * y w ≠ 0` then some ghost
  -- path `b_{i,v}` is prefix-comparable with some path `a_{j,w}`.
  have hRel : ∀ v ∈ {v : V | typ v = γ}, ∀ w ∈ {v : V | typ v = γ},
      y v * y w ≠ 0 → ∃ i j : Fin (D v₀),
        (((zz v i.val).u, (zz v i.val).k).1 = ((zz w j.val).v, (zz w j.val).l).1 ∧
          ((zz v i.val).u, (zz v i.val).k).2 <+: ((zz w j.val).v, (zz w j.val).l).2)
        ∨ Reach sr rg w (endp rg ((zz v i.val).u, (zz v i.val).k).1
            ((zz v i.val).u, (zz v i.val).k).2) := by
    intro v hv w hw hne
    by_contra hall
    push Not at hall
    apply hne
    rw [← hzzsum v, ← hzzsum w, Finset.sum_mul]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hiD : i < D v₀ := by rw [← hDeq v hv]; exact Finset.mem_range.1 hi
    have hjD : j < D v₀ := by rw [← hDeq w hw]; exact Finset.mem_range.1 hj
    obtain ⟨hnp, hnr⟩ := hall ⟨i, hiD⟩ ⟨j, hjD⟩
    have hmid : S.pths (zz v i).u (zz v i).k * S.pth (zz w j).v (zz w j).l = 0 := by
      by_cases hsrc : (zz v i).u = (zz w j).v
      · rw [hsrc]
        refine S.pths_mul_pth_eq_zero _ (fun hp => hnp hsrc hp) (fun hp => hnr ?_)
        obtain ⟨t, htt⟩ := hp
        have hpk : IsPath sr rg (zz v i).u (zz v i).k := (zz v i).isPath_k
        rw [hsrc, ← htt] at hpk
        refine (hzzreach w j).trans ⟨t, hpk.of_append_right, ?_⟩
        rw [← endp_append]
        change endp rg (zz w j).v ((zz w j).l ++ t) = endp rg (zz v i).u (zz v i).k
        rw [hsrc, ← htt]
      · exact S.pths_mul_pth_of_ne _ _ hsrc
    have hz : (S.pth (zz v i).v (zz v i).l * S.pths (zz v i).u (zz v i).k) *
        (S.pth (zz w j).v (zz w j).l * S.pths (zz w j).u (zz w j).k) = 0 := by
      rw [mul_assoc, ← mul_assoc (S.pths (zz v i).u (zz v i).k), hmid, zero_mul, mul_zero]
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hz, smul_zero, smul_zero]
  -- **Step E.**  Proposition 5.4 gives a pair with `y v * y w = 0`; ABR Lemma 5.2 finishes.
  obtain ⟨v, hv, w, hw, hnrel⟩ :=
    exists_pair_unrelated (sr := sr) (rg := rg) hcnt hγ
      (n := fun i : Fin (D v₀) => (zz v₀ i.val).k.length)
      (pa := fun v i => ((zz v i.val).v, (zz v i.val).l))
      (pb := fun v i => ((zz v i.val).u, (zz v i.val).k))
      (fun v hv i => by
        have h1 : (typ v) = typ v₀ := by rw [(hv : typ v = γ), (hv₀ : typ v₀ = γ)]
        rw [htyp] at h1
        simp only at h1
        rw [hDeq v hv] at h1
        exact List.map_inj_left.1 h1 i.val (List.mem_range.2 i.isLt))
      (fun v _ i => by
        have := hzzreach v i.val
        rwa [(zz v i.val).endp_eq] at this)
      (fun v w => y v * y w ≠ 0) hRel
  have hzero : y v * y w = 0 := not_not.1 hnrel
  have hxm : -(y v) ∈ m := by
    have h := m.smul_mem (-(y v)) (hym w)
    rw [smul_eq_mul] at h
    have hcalc : (-(y v)) * (1 - y w) = -(y v) := by
      rw [mul_sub, mul_one, neg_mul, sub_neg_eq_add, hzero, add_zero]
    rwa [hcalc] at h
  have hone : (1 : A) ∈ m := by simpa using m.sub_mem (hym v) hxm
  exact (Ideal.isMaximal_def.mp hm).1 ((Ideal.eq_top_iff_one m).2 hone)

end CohnPath

end DartLean
