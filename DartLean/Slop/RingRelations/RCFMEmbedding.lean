module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_174.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import DartLean.Slop.Radicals.RatHomCentral

/-!
# Every countable `ℚ`-algebra embeds in `RCFM_ω(ℚ)`

`R_174` is the ring of row-and-column-finite `ℕ × ℕ` matrices over `ℚ`.  We show that **every**
countable nontrivial ring admitting a ring map `ℚ → A` (i.e. every countable `ℚ`-algebra) is a
subring of `R_174` (`subringOf_R_174_of_countable`).

The proof has two steps.

* **Mackey's biorthogonal-basis lemma** (`Mackey.exists_basis`).  Let `V` be a vector space with a
  countable spanning family `v`, and let `W` be the span of a countable family `g` of functionals
  that separates the points of `V`.  A back-and-forth Gram–Schmidt produces a basis `b` of `V`
  whose coordinate functionals all lie in `W`, and such that every `φ ∈ W` is nonzero on only
  finitely many `b j`.  (G. W. Mackey, *On infinite-dimensional linear spaces*, Trans. AMS 57
  (1945), 155–207, §I.2.)
* **The representation.**  `A` acts faithfully by left multiplication on `V = ℕ →₀ A`
  (infinite-dimensional even if `A` is not).  Take `g` to run over the functionals
  `x ↦ cᵢ(a · x k)` (`c` a `ℚ`-basis of `A`); their span `W` separates points and is stable under
  precomposition with the action.  In a Mackey basis the `i`-th row of the matrix of `a` is the
  functional `b.coord i ∘ ρ a ∈ W`, hence finitely supported; columns are finite automatically.
-/

@[expose] public section

namespace DartLean

namespace Mackey

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The contribution of one earlier pair to the projection of a vector. -/
noncomputable def tV (o : Option (V × Module.Dual K V)) (x : V) : V :=
  o.elim 0 fun p => p.2 x • p.1

/-- The contribution of one earlier pair to the projection of a functional. -/
noncomputable def tW (o : Option (V × Module.Dual K V)) (φ : Module.Dual K V) :
    Module.Dual K V :=
  o.elim 0 fun p => φ p.1 • p.2

/-- Project a vector away from the earlier pairs. -/
noncomputable def projV (prev : ℕ → Option (V × Module.Dual K V)) (n : ℕ) (x : V) : V :=
  x - ∑ m ∈ Finset.range n, tV (prev m) x

/-- Project a functional away from the earlier pairs. -/
noncomputable def projW (prev : ℕ → Option (V × Module.Dual K V)) (n : ℕ)
    (φ : Module.Dual K V) : Module.Dual K V :=
  φ - ∑ m ∈ Finset.range n, tW (prev m) φ

open Classical in
/-- Step `n` of the back-and-forth: even steps absorb `v (n/2)`, odd steps absorb `g (n/2)`. -/
noncomputable def step (v : ℕ → V) (g : ℕ → Module.Dual K V)
    (prev : ℕ → Option (V × Module.Dual K V)) (n : ℕ) : Option (V × Module.Dual K V) :=
  if n % 2 = 0 then
    if h : ∃ j, g j (projV prev n (v (n / 2))) ≠ 0 then
      some (projV prev n (v (n / 2)),
        (projW prev n (g h.choose) (projV prev n (v (n / 2))))⁻¹ • projW prev n (g h.choose))
    else none
  else
    if h : ∃ y, projW prev n (g (n / 2)) y ≠ 0 then
      some ((projW prev n (g (n / 2)) (projV prev n h.choose))⁻¹ • projV prev n h.choose,
        projW prev n (g (n / 2)))
    else none

/-- The history after `n` steps. -/
noncomputable def hist (v : ℕ → V) (g : ℕ → Module.Dual K V) :
    ℕ → ℕ → Option (V × Module.Dual K V)
  | 0 => fun _ => none
  | n + 1 => Function.update (hist v g n) n (step v g (hist v g n) n)

/-- The pair produced at step `n` (if any). -/
noncomputable def P (v : ℕ → V) (g : ℕ → Module.Dual K V) (n : ℕ) :
    Option (V × Module.Dual K V) :=
  step v g (hist v g n) n

theorem hist_eq (v : ℕ → V) (g : ℕ → Module.Dual K V) :
    ∀ n m, m < n → hist v g n m = P v g m
  | 0, m, h => absurd h (Nat.not_lt_zero m)
  | n + 1, m, h => by
    rw [hist]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
    · rw [Function.update_of_ne h.ne]; exact hist_eq v g n m h
    · rw [Function.update_self]; rfl

/-- Biorthogonality of the earlier pairs. -/
def Bi (prev : ℕ → Option (V × Module.Dual K V)) (n : ℕ) : Prop :=
  ∀ m < n, ∀ m' < n, ∀ p p', prev m = some p → prev m' = some p' →
    p'.2 p.1 = if m = m' then 1 else 0

section lemmas

variable {prev : ℕ → Option (V × Module.Dual K V)} {n : ℕ}

theorem apply_projV (hB : Bi prev n) {m : ℕ} (hm : m < n) {p : V × Module.Dual K V}
    (hp : prev m = some p) (x : V) : p.2 (projV prev n x) = 0 := by
  rw [projV, map_sub, map_sum, Finset.sum_eq_single m]
  · rw [hp, tV, Option.elim_some, map_smul, hB m hm m hm p p hp hp, ite_eq_left rfl, smul_eq_mul,
      mul_one, sub_self]
  · intro m' hm' hne
    rcases h : prev m' with _ | q
    · rw [tV, Option.elim_none, map_zero]
    · rw [tV, Option.elim_some, map_smul, hB m' (Finset.mem_range.mp hm') m hm q p h hp,
        ite_eq_right hne, smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hm) h

theorem projW_apply_fst (hB : Bi prev n) {m : ℕ} (hm : m < n) {p : V × Module.Dual K V}
    (hp : prev m = some p) (φ : Module.Dual K V) : projW prev n φ p.1 = 0 := by
  rw [projW, LinearMap.sub_apply, LinearMap.sum_apply,
    Finset.sum_eq_single m]
  · rw [hp, tW, Option.elim_some, LinearMap.smul_apply, hB m hm m hm p p hp hp, ite_eq_left rfl,
      smul_eq_mul, mul_one, sub_self]
  · intro m' hm' hne
    rcases h : prev m' with _ | q
    · rw [tW, Option.elim_none, LinearMap.zero_apply]
    · rw [tW, Option.elim_some, LinearMap.smul_apply,
        hB m hm m' (Finset.mem_range.mp hm') p q hp h, ite_eq_right (Ne.symm hne), smul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr hm) h

theorem projW_projV_left (hB : Bi prev n) (φ : Module.Dual K V) (x : V) :
    projW prev n φ (projV prev n x) = φ (projV prev n x) := by
  rw [projW, LinearMap.sub_apply, LinearMap.sum_apply,
    Finset.sum_eq_zero, sub_zero]
  intro m hm
  rcases h : prev m with _ | q
  · rw [tW, Option.elim_none, LinearMap.zero_apply]
  · rw [tW, Option.elim_some, LinearMap.smul_apply,
      apply_projV hB (Finset.mem_range.mp hm) h, smul_zero]

theorem projW_projV_right (hB : Bi prev n) (φ : Module.Dual K V) (x : V) :
    projW prev n φ (projV prev n x) = projW prev n φ x := by
  rw [projV, map_sub, map_sum, Finset.sum_eq_zero, sub_zero]
  intro m hm
  rcases h : prev m with _ | q
  · rw [tV, Option.elim_none, map_zero]
  · rw [tV, Option.elim_some, map_smul,
      projW_apply_fst hB (Finset.mem_range.mp hm) h, smul_zero]

theorem projW_mem {W : Submodule K (Module.Dual K V)}
    (hW : ∀ m < n, ∀ p, prev m = some p → p.2 ∈ W) {φ : Module.Dual K V} (hφ : φ ∈ W) :
    projW prev n φ ∈ W := by
  refine W.sub_mem hφ (W.sum_mem fun m hm => ?_)
  rcases h : prev m with _ | q
  · rw [tW, Option.elim_none]; exact W.zero_mem
  · rw [tW, Option.elim_some]; exact W.smul_mem _ (hW m (Finset.mem_range.mp hm) q h)

variable {v : ℕ → V} {g : ℕ → Module.Dual K V}

/-- The new pair is biorthogonal to the old ones and to itself. -/
theorem step_spec (hB : Bi prev n) {p : V × Module.Dual K V} (hp : step v g prev n = some p) :
    (∀ m < n, ∀ q, prev m = some q → p.2 q.1 = 0 ∧ q.2 p.1 = 0) ∧ p.2 p.1 = 1 := by
  unfold step at hp
  split_ifs at hp with h0 h1 h1
  · cases hp
    have hne : projW prev n (g h1.choose) (projV prev n (v (n / 2))) ≠ 0 := by
      rw [projW_projV_left hB]; exact h1.choose_spec
    refine ⟨fun m hm q hq => ⟨?_, apply_projV hB hm hq _⟩, ?_⟩
    · simp only [LinearMap.smul_apply, projW_apply_fst hB hm hq, smul_zero]
    · simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]
  · cases hp
    have hne : projW prev n (g (n / 2)) (projV prev n h1.choose) ≠ 0 := by
      rw [projW_projV_right hB]; exact h1.choose_spec
    refine ⟨fun m hm q hq => ⟨projW_apply_fst hB hm hq _, ?_⟩, ?_⟩
    · simp only [map_smul, apply_projV hB hm hq, smul_zero]
    · simp only [map_smul, smul_eq_mul, inv_mul_cancel₀ hne]

theorem step_mem {W : Submodule K (Module.Dual K V)} (hg : ∀ j, g j ∈ W)
    (hW : ∀ m < n, ∀ p, prev m = some p → p.2 ∈ W) {p : V × Module.Dual K V}
    (hp : step v g prev n = some p) : p.2 ∈ W := by
  unfold step at hp
  split_ifs at hp with h0 h1 h1 <;> cases hp
  · exact W.smul_mem _ (projW_mem hW (hg _))
  · exact projW_mem hW (hg _)

end lemmas

variable (v : ℕ → V) (g : ℕ → Module.Dual K V)

theorem bi_hist : ∀ n, Bi (hist v g n) n
  | 0 => fun m hm => absurd hm (Nat.not_lt_zero m)
  | n + 1 => by
    have ih := bi_hist n
    have hP : ∀ m < n, hist v g n m = P v g m := hist_eq v g n
    have hQ : ∀ m < n + 1, hist v g (n + 1) m = P v g m := hist_eq v g (n + 1)
    intro m hm m' hm' p p' h h'
    rw [hQ m hm] at h
    rw [hQ m' hm'] at h'
    have hsp := fun {p} (hp : P v g n = some p) => step_spec (v := v) (g := g) ih hp
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hm | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm' with hm' | rfl
    · rw [← hP m hm] at h; rw [← hP m' hm'] at h'
      exact ih m hm m' hm' p p' h h'
    · rw [ite_eq_right hm.ne]
      exact ((hsp h').1 m hm p (by rw [hP m hm]; exact h)).1
    · rw [ite_eq_right hm'.ne']
      exact ((hsp h).1 m' hm' p' (by rw [hP m' hm']; exact h')).2
    · rw [h] at h'; cases h'; rw [ite_eq_left rfl]; exact (hsp h).2

theorem bi_P {m m' : ℕ} {p p' : V × Module.Dual K V} (h : P v g m = some p)
    (h' : P v g m' = some p') : p'.2 p.1 = if m = m' then 1 else 0 := by
  have hl : m < max m m' + 1 := Nat.lt_succ_of_le (le_max_left _ _)
  have hl' : m' < max m m' + 1 := Nat.lt_succ_of_le (le_max_right _ _)
  refine bi_hist v g _ m hl m' hl' p p' ?_ ?_
  · rw [hist_eq v g _ m hl]; exact h
  · rw [hist_eq v g _ m' hl']; exact h'

theorem P_mem : ∀ n, ∀ p, P v g n = some p → p.2 ∈ Submodule.span K (Set.range g) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    refine step_mem (fun j => Submodule.subset_span (Set.mem_range_self j)) (fun m hm q hq => ?_) hp
    rw [hist_eq v g n m hm] at hq
    exact ih m hm q hq

/-- The index set of the produced pairs. -/
def Idx : Type := {n : ℕ // (P v g n).isSome}

instance : DecidableEq (Idx v g) := inferInstanceAs (DecidableEq {m : ℕ // (P v g m).isSome})

/-- The produced vectors. -/
noncomputable def bv (i : Idx v g) : V := ((P v g i.val).get i.property).1

/-- The produced functionals. -/
noncomputable def bw (i : Idx v g) : Module.Dual K V := ((P v g i.val).get i.property).2

theorem bw_bv (i j : Idx v g) : bw v g i (bv v g j) = if j = i then 1 else 0 := by
  rw [bw, bv, bi_P v g (Option.eq_some_of_isSome j.property) (Option.eq_some_of_isSome i.property)]
  by_cases h : j = i
  · rw [ite_eq_left (congrArg Subtype.val h), ite_eq_left h]
  · rw [ite_eq_right fun h' => h (Subtype.ext h'), ite_eq_right h]

theorem fst_mem_span {n : ℕ} {p : V × Module.Dual K V} (h : P v g n = some p) :
    p.1 ∈ Submodule.span K (Set.range (bv v g)) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨n, by rw [h]; rfl⟩, by simp [bv, h]⟩)

theorem snd_mem_span {n : ℕ} {p : V × Module.Dual K V} (h : P v g n = some p) :
    p.2 ∈ Submodule.span K (Set.range (bw v g)) :=
  Submodule.subset_span (Set.mem_range.mpr ⟨⟨n, by rw [h]; rfl⟩, by simp [bw, h]⟩)

variable {v g}

theorem v_mem_span (hg : ∀ x : V, x ≠ 0 → ∃ n, g n x ≠ 0) (k : ℕ) :
    v k ∈ Submodule.span K (Set.range (bv v g)) := by
  set n := 2 * k
  have hsum : ∀ x, ∑ m ∈ Finset.range n, tV (hist v g n m) x ∈
      Submodule.span K (Set.range (bv v g)) := fun x =>
    Submodule.sum_mem _ fun m hm => by
      rw [hist_eq v g n m (Finset.mem_range.mp hm)]
      rcases h : P v g m with _ | q
      · rw [tV, Option.elim_none]; exact Submodule.zero_mem _
      · rw [tV, Option.elim_some]; exact Submodule.smul_mem _ _ (fst_mem_span v g h)
  have hk : v k = projV (hist v g n) n (v (n / 2)) +
      ∑ m ∈ Finset.range n, tV (hist v g n m) (v (n / 2)) := by
    rw [projV, sub_add_cancel, show n / 2 = k by omega]
  rw [hk]
  refine Submodule.add_mem _ ?_ (hsum _)
  by_cases h : ∃ j, g j (projV (hist v g n) n (v (n / 2))) ≠ 0
  · obtain ⟨w, hP⟩ : ∃ w, P v g n = some (projV (hist v g n) n (v (n / 2)), w) :=
      ⟨_, by rw [P, step, ite_eq_left (by omega), dite_eq_left h]⟩
    exact fst_mem_span v g hP
  · by_contra hc
    exact h (hg _ fun h0 => hc (h0 ▸ Submodule.zero_mem _))

theorem g_mem_span (k : ℕ) : g k ∈ Submodule.span K (Set.range (bw v g)) := by
  set n := 2 * k + 1
  have hsum : ∀ φ, ∑ m ∈ Finset.range n, tW (hist v g n m) φ ∈
      Submodule.span K (Set.range (bw v g)) := fun φ =>
    Submodule.sum_mem _ fun m hm => by
      rw [hist_eq v g n m (Finset.mem_range.mp hm)]
      rcases h : P v g m with _ | q
      · rw [tW, Option.elim_none]; exact Submodule.zero_mem _
      · rw [tW, Option.elim_some]; exact Submodule.smul_mem _ _ (snd_mem_span v g h)
  have hk : g k = projW (hist v g n) n (g (n / 2)) +
      ∑ m ∈ Finset.range n, tW (hist v g n m) (g (n / 2)) := by
    rw [projW, sub_add_cancel, show n / 2 = k by omega]
  rw [hk]
  refine Submodule.add_mem _ ?_ (hsum _)
  by_cases h : ∃ y, projW (hist v g n) n (g (n / 2)) y ≠ 0
  · obtain ⟨y, hP⟩ : ∃ y, P v g n = some (y, projW (hist v g n) n (g (n / 2))) :=
      ⟨_, by rw [P, step, ite_eq_right (by omega), dite_eq_left h]⟩
    exact snd_mem_span v g hP
  · push Not at h
    rw [show projW (hist v g n) n (g (n / 2)) = 0 from LinearMap.ext h]
    exact Submodule.zero_mem _

theorem linearIndependent_bv : LinearIndependent K (bv v g) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have := congrArg (bw v g i) hs
  rw [map_sum, map_zero, Finset.sum_eq_single i] at this
  · simpa [bw_bv] using this
  · intro j _ hj; simp [bw_bv, hj]
  · intro h; exact absurd hi h

/-- **Mackey's lemma**, in the form used here. -/
theorem exists_basis (hv : Submodule.span K (Set.range v) = ⊤)
    (hg : ∀ x : V, x ≠ 0 → ∃ n, g n x ≠ 0) :
    ∃ (ι : Type) (b : Module.Basis ι K V), Countable ι ∧
      (∀ i, b.coord i ∈ Submodule.span K (Set.range g)) ∧
      ∀ φ ∈ Submodule.span K (Set.range g), {j | φ (b j) ≠ 0}.Finite := by
  have hspan : ⊤ ≤ Submodule.span K (Set.range (bv v g)) := by
    rw [← hv, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact v_mem_span hg k
  let b := Module.Basis.mk linearIndependent_bv hspan
  have hb : ∀ i, b i = bv v g i := fun i => Module.Basis.mk_apply _ _ i
  have hcoord : ∀ i, b.coord i = bw v g i := fun i => b.ext fun j => by
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, hb, bw_bv, Finsupp.single_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  refine ⟨Idx v g, b, Subtype.countable, fun i => ?_, fun φ hφ => ?_⟩
  · rw [hcoord]; exact P_mem v g _ _ (Option.eq_some_of_isSome i.property)
  · have hle : Submodule.span K (Set.range g) ≤ Submodule.span K (Set.range (bw v g)) := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact g_mem_span k
    have hφ' := hle hφ
    clear hφ
    induction hφ' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine (Set.finite_singleton i).subset fun j hj => ?_
      by_contra hne
      exact hj (by rw [hb, bw_bv, ite_eq_right (by simpa using hne)])
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.union hy).subset fun j hj => ?_
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hc
      exact hj (by rw [LinearMap.add_apply, hc.1, hc.2, add_zero])
    | smul a x _ hx =>
      refine hx.subset fun j hj => ?_
      by_contra hc
      exact hj (by rw [LinearMap.smul_apply, not_not.mp hc, smul_zero])

end Mackey

/-! ### The representation on `ℕ →₀ A` -/

section Rep

variable (A : Type*) [Ring A] [Algebra ℚ A]

/-- `A` acting on `ℕ →₀ A` by left multiplication in every coordinate. -/
noncomputable def lmulRep : A →+* Module.End ℚ (ℕ →₀ A) where
  toFun a := Finsupp.mapRange.linearMap (LinearMap.mulLeft ℚ a)
  map_one' := LinearMap.ext fun x => Finsupp.ext fun i => by simp
  map_mul' a b := LinearMap.ext fun x => Finsupp.ext fun i => by simp
  map_zero' := LinearMap.ext fun x => Finsupp.ext fun i => by simp
  map_add' a b := LinearMap.ext fun x => Finsupp.ext fun i => by simp [add_mul]

theorem lmulRep_apply (a : A) (x : ℕ →₀ A) (k : ℕ) : lmulRep A a x k = a * x k := by
  simp [lmulRep]

theorem lmulRep_injective : Function.Injective (lmulRep A) := by
  intro a b h
  have := congrArg (fun f : Module.End ℚ (ℕ →₀ A) => f (Finsupp.single 0 1) 0) h
  simpa [lmulRep_apply] using this

/-- **Every countable nontrivial `ℚ`-algebra is a subring of `RCFM_ω(ℚ)`.** -/
theorem subringOf_R_174_of_countable [Countable A] [Nontrivial A] : SubringOf A R_174 := by
  set ρ := lmulRep A
  let c := Module.Basis.ofVectorSpace ℚ A
  have := c.index_nonempty
  obtain ⟨e, he⟩ : ∃ e : ℕ → ℕ × Module.Basis.ofVectorSpaceIndex ℚ A × A,
      Function.Surjective e := exists_surjective_nat _
  let g : ℕ → Module.Dual ℚ (ℕ →₀ A) := fun n =>
    c.coord (e n).2.1 ∘ₗ FunLike.evalLinearMap ℚ (ℕ →₀ A) (e n).1 ∘ₗ ρ (e n).2.2
  obtain ⟨v, hv⟩ := exists_surjective_nat (ℕ →₀ A)
  have hvspan : Submodule.span ℚ (Set.range v) = ⊤ := by
    rw [hv.range_eq]; exact Submodule.span_univ
  have hsep : ∀ x : ℕ →₀ A, x ≠ 0 → ∃ n, g n x ≠ 0 := by
    intro x hx
    obtain ⟨k, hk⟩ := Finsupp.ne_iff.mp hx
    have hr : c.repr (x k) ≠ 0 := fun h => hk (c.repr.map_eq_zero_iff.mp h)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hr
    obtain ⟨n, hn⟩ := he (k, i, 1)
    refine ⟨n, ?_⟩
    simpa [g, hn, ρ, lmulRep_apply] using hi
  set W := Submodule.span ℚ (Set.range g)
  have hstab : ∀ a, ∀ φ ∈ W, φ ∘ₗ ρ a ∈ W := by
    intro a φ hφ
    have hle : W ≤ W.comap (ρ a).dualMap := by
      rw [Submodule.span_le]
      rintro _ ⟨n, rfl⟩
      obtain ⟨m, hm⟩ := he ((e n).1, (e n).2.1, (e n).2.2 * a)
      refine Submodule.subset_span ⟨m, ?_⟩
      have hm1 : (e m).1 = (e n).1 := by rw [hm]
      have hm2 : (e m).2.1 = (e n).2.1 := by rw [hm]
      have hm3 : (e m).2.2 = (e n).2.2 * a := by rw [hm]
      simp only [g, hm2, hm3, map_mul, Module.End.mul_eq_comp,
        LinearMap.dualMap_apply']
      rw [hm1]
      rfl
    exact hle hφ
  obtain ⟨ι, b, hι, hcoord, hfin⟩ := Mackey.exists_basis hvspan hsep
  have : Infinite ι := by
    by_contra hfin'
    rw [not_infinite_iff_finite] at hfin'
    have : Module.Finite ℚ (ℕ →₀ A) := b.finiteDimensional_of_finite
    have hinj : Function.Injective
        (Finsupp.mapRange.linearMap (Algebra.linearMap ℚ A) : (ℕ →₀ ℚ) →ₗ[ℚ] ℕ →₀ A) := by
      intro x y h
      ext k
      have := congrArg (fun z : ℕ →₀ A => z k) h
      simpa using (algebraMap ℚ A).injective this
    have : Module.Finite ℚ (ℕ →₀ ℚ) := FiniteDimensional.of_injective _ hinj
    exact Module.not_finite_of_infinite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ)) this
  have := Encodable.ofCountable ι
  let eq : ι ≃ ℕ := (Denumerable.ofEncodableOfInfinite ι).eqv
  let b' := b.reindex eq
  let ψ : A →+* Module.End ℚ (ℕ →₀ ℚ) := b'.repr.conjRingEquiv.toRingHom.comp ρ
  have hmem : ∀ a, ψ a ∈ R_174Sub := by
    intro a i
    have key : ∀ j, EndFinsupp.entry (ψ a) i j = (b.coord (eq.symm i) ∘ₗ ρ a) (b (eq.symm j)) := by
      intro j
      simp [ψ, EndFinsupp.entry_def, b']
    have hF := hfin _ (hstab a _ (hcoord (eq.symm i)))
    refine (hF.preimage eq.symm.injective.injOn).subset fun j hj => ?_
    simpa [key] using hj
  refine ⟨ψ.codRestrict R_174Sub hmem, fun x y h => ?_⟩
  have h' : ψ x = ψ y := congrArg Subtype.val h
  exact lmulRep_injective A (b'.repr.conjRingEquiv.injective h')

/-- Variant of `subringOf_R_174_of_countable` for a ring given only a ring map from `ℚ`. -/
theorem subringOf_R_174_of_ratHom {B : Type*} [Ring B] [Countable B] [Nontrivial B]
    (f : ℚ →+* B) : SubringOf B R_174 :=
  letI : Algebra ℚ B := f.toAlgebra' (DartLean.rat_commute f)
  subringOf_R_174_of_countable B

end Rep

end DartLean
