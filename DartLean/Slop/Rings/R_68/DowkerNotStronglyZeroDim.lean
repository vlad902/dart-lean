module

public import Mathlib.Topology.Separation.DisjointCover
public import DartLean.Slop.Rings.R_68.DowkerSpace

@[expose] public section

/-!
# `βM` is not zero-dimensional

C. H. Dowker, *Local dimension of normal spaces*, Quart. J. Math. Oxford (2) **6** (1955),
101–120, §6, pp. 114–117.  `M` is Dowker's zero-dimensional space (`DartLean.Slop.Rings.R_68.DowkerSpace`);
here we prove that its Stone–Čech compactification has *no* base of clopen sets, which is the
property DaRT's `RING_000068` asks of the underlying space of `C(X)`.

## The combinatorial core, Dowker [6.2] (p. 115)

> **[6.2]** For each finite covering `{U_i}` of `M` and `p ∈ I` there is a neighbourhood (open
> interval) `W` of `p` in `I` and an `α ∈ T` such that, for some `U_j` of the covering,
> `(T'_α × W) ∩ M ⊆ U_j`.

Dowker's proof, transcribed: for `p ∈ I` pick `β ∈ T` with `T'_β × p ⊆ M`; let `W_n(p)` be the
`n⁻¹`-neighbourhood of `p` and let `V(j,n)` be the set of `α ∈ T'_β` such that for some `γ < α`,
`((γ, α+1) × W_n(p)) ∩ M ⊆ U_j`.  `V(j,n)` is open, and the `V(j,n)` cover `T'_β` because each
`(α, p) ∈ M` lies in some `U_j = G_j ∩ M` and hence in a product neighbourhood
`(γ, α+1) × W_n(p) ⊆ G_j`.  Adding `T_β` gives a *countable* open cover of `T`, so Dowker [6.1]
(`DartLean.Slop.Rings.R_68.OmegaOneTailCover`) produces `j`, `n` and `α` with `T'_α ⊆ V(j,n)`; each
`α' ∈ T'_α` then lies in its own interval `(γ, α'+1)`, which gives the claim.

This is `DartLean.R_68.exists_tail_ball_subset_of_isOpen_cover`.

## Replacing Dowker's dimension theory

Dowker deduces `dim βM ≥ 1` from [6.2]; we only need the following consequence, proved directly
from [6.2] and stated for the two open sets `O₀ = {p < 1}`, `O₁ = {p > 0}` of `M`:

> `M` has **no** finite family of pairwise disjoint open sets which covers it and refines
> `{O₀, O₁}` (`DartLean.R_68.not_exists_disjoint_open_refinement`).

Indeed [6.2] attaches to each `p ∈ I` a ball `W_p` and an ordinal `α_p`; finitely many `W_p`
cover the compact `I`; the finitely many ordinals have a maximum `α*`; two overlapping balls must
carry the *same* index, because their overlap contains a **rational** `q`, and `(β, q) ∈ M` for
every `β < ω₁`, so one point of `M` would lie in two disjoint members; hence the balls grouped by
index form a partition of the connected space `I` into open sets, so a single index `j` occurs
and `(T'_{α*} × I) ∩ M ⊆ U_j`.  But `(β, 0)` and `(β, 1)` are both in `M`, and no member of a
refinement of `{O₀, O₁}` can contain both.

## `βM`

`βM` is compact Hausdorff, so if it had a base of clopen sets it would be profinite, and
Mathlib's `TopologicalSpace.IsOpenCover.exists_finite_nonempty_disjoint_clopen_cover` would refine
the two-element open cover `{(p < 1), (p > 0)}` of `βM` — pulled back along `stoneCechUnit` this
is exactly the family ruled out above.  Here `p : βM → I` is the Stone–Čech extension of the
second-coordinate map `DartLean.R_68.proj`.

## Main results

* `DartLean.R_68.exists_tail_ball_subset_of_isOpen_cover` — Dowker [6.2];
* `DartLean.R_68.not_exists_disjoint_open_refinement` — the no-refinement theorem;
* `DartLean.R_68.not_isTopologicalBasis_clopens_stoneCech` — `βM` has no base of clopen sets;
* `DartLean.R_68.isTopologicalBasis_clopens_of_homeomorph`,
  `DartLean.R_68.homeomorphStoneCech` — general transfer along a homeomorphism (both conditions
  of DaRT's `RING_000068` parameter survive `Shrink` and `ULift`, which is how the witness is used).
-/

namespace DartLean
namespace R_68

open Order Set TopologicalSpace
open scoped Ordinal

/-! ### An auxiliary interval lemma -/

/-- Every nonzero ordinal in an open set `A` has a half-open interval neighbourhood `(γ, α] ⊆ A`:
for a limit ordinal this is `exists_Ioc_subset_of_isSuccLimit`, and for a successor `α = γ + 1`
the interval `(γ, α]` is the singleton `{α}`. -/
theorem exists_Ioc_subset_of_pos {A : Set Ordinal.{0}} (hA : IsOpen A) {α : Ordinal.{0}}
    (hαA : α ∈ A) (hα : 0 < α) : ∃ γ < α, Set.Ioc γ α ⊆ A := by
  by_cases hlim : IsSuccLimit α
  · exact exists_Ioc_subset_of_isSuccLimit hA hαA hlim
  · rw [Order.not_isSuccLimit_iff] at hlim
    rcases hlim with hmin | hpre
    · exact absurd (hmin.eq_bot) (by simpa using hα.ne')
    · obtain ⟨γ, hγ⟩ := Order.not_isSuccPrelimit_iff.1 hpre
      refine ⟨γ, hγ.lt, fun x hx => ?_⟩
      rcases eq_or_lt_of_le hx.2 with rfl | h
      · exact hαA
      · exact absurd h (hγ.2 hx.1)

/-! ### Dowker [6.2] -/

/-- **Dowker [6.2]**, *Local dimension of normal spaces*, p. 115: for a finite open cover `U` of
`M` and a point `p ∈ I` there are an index `j`, an ordinal `α < ω₁` and a radius `ε > 0` such that
every point of `M` lying over the tail `T'_α` with real coordinate within `ε` of `p` belongs to
`U j`. -/
theorem exists_tail_ball_subset_of_isOpen_cover {ι : Type*} [Finite ι] {U : ι → Set ↥DowkerM}
    (hU : ∀ j, IsOpen (U j)) (hcov : ∀ z : ↥DowkerM, ∃ j, z ∈ U j)
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (j : ι) (α : Ordinal.{0}) (ε : ℝ), α < ω₁ ∧ 0 < ε ∧
      ∀ z : ↥DowkerM, (z : Ordinal.{0} × ℝ).1 ∈ tail α →
        |(z : Ordinal.{0} × ℝ).2 - p| < ε → z ∈ U j := by
  classical
  obtain ⟨β, hβ, hβM⟩ := exists_tail_forall_mem_DowkerM hp
  -- `V (j, n)` : the ordinals `α` admitting `γ < α` with `((γ, α] × W n) ∩ M ⊆ U j`.
  set W : ℕ → Set ℝ := fun n => Metric.ball p (1 / (n + 1)) with hWdef
  set V : ι × ℕ → Set Ordinal.{0} := fun jn =>
    {α | ∃ γ < α, ∀ z : ↥DowkerM, (z : Ordinal.{0} × ℝ).1 ∈ Set.Ioc γ α →
      (z : Ordinal.{0} × ℝ).2 ∈ W jn.2 → z ∈ U jn.1} with hVdef
  have hVopen : ∀ jn, IsOpen (V jn) := by
    intro jn
    rw [isOpen_iff_forall_mem_open]
    rintro α ⟨γ, hγ, hsub⟩
    refine ⟨Set.Ioc γ α, ?_, (isClopen_Ioc γ α).isOpen, ⟨hγ, le_rfl⟩⟩
    rintro α' hα'
    exact ⟨γ, hα'.1, fun z hz hz2 => hsub z ⟨hz.1, hz.2.trans hα'.2⟩ hz2⟩
  -- the countable cover of `T` : the `V (j, n)` together with `T_β`
  set C : (ι × ℕ) ⊕ Unit → Set Ordinal.{0} :=
    Sum.elim V (fun _ => Set.Iio (Order.succ β)) with hCdef
  have hCopen : ∀ k, IsOpen (C k) := by
    rintro (jn | u)
    · exact hVopen jn
    · exact isOpen_Iio
  have hcovC : T ⊆ ⋃ k, C k := by
    intro α hα
    rcases le_or_gt α β with h | h
    · exact Set.mem_iUnion.2 ⟨Sum.inr (), Order.lt_succ_of_le h⟩
    · have hβ0 : (0 : Ordinal.{0}) ≤ β := by rw [← Ordinal.bot_eq_zero]; exact bot_le
      have hαpos : 0 < α := lt_of_le_of_lt hβ0 h
      have hzM : ((α, p) : Ordinal.{0} × ℝ) ∈ DowkerM := hβM α ⟨h, hα⟩
      obtain ⟨j, hj⟩ := hcov ⟨(α, p), hzM⟩
      obtain ⟨G, hG, hGeq⟩ := isOpen_induced_iff.1 (hU j)
      have hmem : ((α, p) : Ordinal.{0} × ℝ) ∈ G := by
        have : (⟨(α, p), hzM⟩ : ↥DowkerM) ∈ Subtype.val ⁻¹' G := by rw [hGeq]; exact hj
        exact this
      obtain ⟨A, B, hA, hB, hαA, hpB, hABG⟩ := isOpen_prod_iff.1 hG α p hmem
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB p hpB
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      obtain ⟨γ, hγ, hγA⟩ := exists_Ioc_subset_of_pos hA hαA hαpos
      refine Set.mem_iUnion.2 ⟨Sum.inl (j, n), γ, hγ, fun z hz1 hz2 => ?_⟩
      have hzG : (z : Ordinal.{0} × ℝ) ∈ G :=
        hABG ⟨hγA hz1, hball (Metric.ball_subset_ball hn.le hz2)⟩
      have : z ∈ Subtype.val ⁻¹' G := hzG
      rwa [hGeq] at this
  obtain ⟨k, α, hα, hsub⟩ := exists_tail_subset_of_isOpen_cover hCopen hcovC
  match k, hsub with
  | Sum.inr _, hsub =>
    -- absurd: a tail is not contained in an initial segment
    exfalso
    set δ : Ordinal.{0} := Order.succ (max α β) with hδdef
    have hδlt : δ < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt (max_lt hα hβ)
    have hδα : α < δ := Order.lt_succ_of_le (le_max_left _ _)
    have hδβ : β < δ := Order.lt_succ_of_le (le_max_right _ _)
    have : δ ∈ Set.Iio (Order.succ β) := hsub ⟨hδα, hδlt⟩
    exact absurd (Order.lt_succ_iff.1 this) (not_le.2 hδβ)
  | Sum.inl (j, n), hsub =>
    refine ⟨j, α, 1 / (n + 1), hα, by positivity, fun z hz1 hz2 => ?_⟩
    obtain ⟨γ, hγ, hsub'⟩ := hsub hz1
    refine hsub' z ⟨hγ, le_rfl⟩ ?_
    rw [hWdef]
    simpa [Metric.mem_ball, Real.dist_eq] using hz2

/-! ### No disjoint clopen refinement of `{O₀, O₁}` -/

/-- The open set `{p < 1}` of `M`. -/
def O₀ : Set ↥DowkerM := {z | (z : Ordinal.{0} × ℝ).2 < 1}

/-- The open set `{p > 0}` of `M`. -/
def O₁ : Set ↥DowkerM := {z | 0 < (z : Ordinal.{0} × ℝ).2}

theorem isOpen_O₀ : IsOpen O₀ := isOpen_lt (continuous_subtypeVal.snd) continuous_const

theorem isOpen_O₁ : IsOpen O₁ := isOpen_lt continuous_const (continuous_subtypeVal.snd)

theorem O₀_union_O₁ : O₀ ∪ O₁ = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  rcases lt_or_ge (z : Ordinal.{0} × ℝ).2 1 with h | h
  · exact Or.inl h
  · exact Or.inr (lt_of_lt_of_le zero_lt_one h)

/-- Every rational level of `[0,1]` over a countable ordinal is a point of `M` (specialisation of
`mem_DowkerM_of_rat` to the two endpoints). -/
theorem mem_DowkerM_zero {β : Ordinal.{0}} (hβ : β < ω₁) : ((β, (0 : ℝ))) ∈ DowkerM := by
  simpa using mem_DowkerM_of_rat 0 (by norm_num) hβ

theorem mem_DowkerM_one {β : Ordinal.{0}} (hβ : β < ω₁) : ((β, (1 : ℝ))) ∈ DowkerM := by
  simpa using mem_DowkerM_of_rat 1 (by norm_num) hβ

/-- **The heart of the example.**  `M` admits no finite family of pairwise disjoint open sets
which covers it and refines the two-element cover `{O₀, O₁}`.  (Dowker's `dim βM ≥ 1`, in the only
form this file needs; see the module docstring for the proof.) -/
theorem not_exists_disjoint_open_refinement {ι : Type*} [Finite ι] (U : ι → Set ↥DowkerM)
    (hU : ∀ i, IsOpen (U i)) (hcov : ∀ z : ↥DowkerM, ∃ i, z ∈ U i)
    (hdisj : Pairwise (Function.onFun Disjoint U))
    (href : ∀ i, U i ⊆ O₀ ∨ U i ⊆ O₁) : False := by
  classical
  -- Step 1: Dowker [6.2] at every point of `I`.
  have key : ∀ p : ↥(Set.Icc (0 : ℝ) 1), ∃ (j : ι) (α : Ordinal.{0}) (ε : ℝ), α < ω₁ ∧ 0 < ε ∧
      ∀ z : ↥DowkerM, (z : Ordinal.{0} × ℝ).1 ∈ tail α →
        |(z : Ordinal.{0} × ℝ).2 - (p : ℝ)| < ε → z ∈ U j :=
    fun p => exists_tail_ball_subset_of_isOpen_cover hU hcov p.property
  choose jj aa ee haa hee hUU using key
  -- Step 2: compactness of `I` and a single ordinal `A`.
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun p : ↥(Set.Icc (0 : ℝ) 1) => Metric.ball (p : ℝ) (ee p))
    (fun _ => Metric.isOpen_ball)
    (fun x hx => Set.mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hee _)⟩)
  set A : Ordinal.{0} := t.sup aa with hAdef
  have hω₁pos : (⊥ : Ordinal.{0}) < ω₁ := by
    rw [Ordinal.bot_eq_zero]
    exact Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one
  have hAlt : A < ω₁ := by
    rw [hAdef, Finset.sup_lt_iff hω₁pos]
    exact fun p _ => haa p
  have hAle : ∀ p ∈ t, aa p ≤ A := fun p hp => Finset.le_sup hp
  -- a point of `M` over a fixed ordinal `β ∈ T'_A`, at a rational height
  obtain ⟨b, hb⟩ := tail_nonempty hAlt
  -- Step 3: overlapping balls carry the same index.
  have hsame : ∀ p ∈ t, ∀ q ∈ t, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      x ∈ Metric.ball (p : ℝ) (ee p) → x ∈ Metric.ball (q : ℝ) (ee q) → jj p = jj q := by
    intro p hpt q hqt x hx hxp hxq
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1
      (Metric.isOpen_ball.inter Metric.isOpen_ball) x ⟨hxp, hxq⟩
    have hlt : max 0 (x - δ) < min 1 (x + δ) := by
      refine max_lt (lt_min zero_lt_one (by linarith [hx.1])) (lt_min ?_ (by linarith))
      linarith [hx.2]
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hr1)
    have hr1' : (r : ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hr2 (min_le_left _ _))
    have hrIcc : ((r : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := ⟨hr0, hr1'⟩
    have hrball : (r : ℝ) ∈ Metric.ball x δ := by
      have h1 : x - δ < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hr1
      have h2 : (r : ℝ) < x + δ := lt_of_lt_of_le hr2 (min_le_right _ _)
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨hrp, hrq⟩ := hδsub hrball
    -- the point `(b, r)` of `M` lies in both `U (jj p)` and `U (jj q)`
    set z : ↥DowkerM := ⟨(b, (r : ℝ)), mem_DowkerM_of_rat r hrIcc hb.2⟩ with hzdef
    have hzp : z ∈ U (jj p) := by
      refine hUU p z (tail_subset_tail (hAle p hpt) hb) ?_
      simpa [hzdef, Real.dist_eq, abs_sub_comm] using hrp
    have hzq : z ∈ U (jj q) := by
      refine hUU q z (tail_subset_tail (hAle q hqt) hb) ?_
      simpa [hzdef, Real.dist_eq, abs_sub_comm] using hrq
    by_contra hne
    exact Set.disjoint_left.1 (hdisj hne) hzp hzq
  -- Step 4: connectedness of `I` forces a single index.
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨p₀, hp₀t, hp₀⟩ := Set.mem_iUnion₂.1 (ht h0)
  set i₀ : ι := jj p₀ with hi₀def
  set u : Set ℝ := ⋃ p ∈ t.filter (fun p => jj p = i₀), Metric.ball (p : ℝ) (ee p) with hudef
  set v : Set ℝ := ⋃ p ∈ t.filter (fun p => jj p ≠ i₀), Metric.ball (p : ℝ) (ee p) with hvdef
  have huopen : IsOpen u := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hvopen : IsOpen v := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hsubuv : Set.Icc (0 : ℝ) 1 ⊆ u ∪ v := by
    intro x hx
    obtain ⟨p, hpt, hxp⟩ := Set.mem_iUnion₂.1 (ht hx)
    by_cases hjp : jj p = i₀
    · exact Or.inl (Set.mem_biUnion (Finset.mem_filter.2 ⟨hpt, hjp⟩) hxp)
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.2 ⟨hpt, hjp⟩) hxp)
  have hunonempty : (Set.Icc (0 : ℝ) 1 ∩ u).Nonempty :=
    ⟨0, h0, Set.mem_biUnion (Finset.mem_filter.2 ⟨hp₀t, rfl⟩) hp₀⟩
  have hvempty : Set.Icc (0 : ℝ) 1 ∩ v = ∅ := by
    by_contra hne
    obtain ⟨x, hx, hxu, hxv⟩ := isPreconnected_Icc u v huopen hvopen hsubuv hunonempty
      (Set.ne_empty_iff_nonempty.1 hne)
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 hxu
    obtain ⟨q, hq, hxq⟩ := Set.mem_iUnion₂.1 hxv
    obtain ⟨hpt, hpj⟩ := Finset.mem_filter.1 hp
    obtain ⟨hqt, hqj⟩ := Finset.mem_filter.1 hq
    exact hqj (by rw [← hsame p hpt q hqt x hx hxp hxq, hpj])
  have hall : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∃ p ∈ t, jj p = i₀ ∧ x ∈ Metric.ball (p : ℝ) (ee p) := by
    intro x hx
    rcases hsubuv hx with h | h
    · obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.1 h
      obtain ⟨hpt, hpj⟩ := Finset.mem_filter.1 hp
      exact ⟨p, hpt, hpj, hxp⟩
    · exact absurd (Set.eq_empty_iff_forall_notMem.1 hvempty x ⟨hx, h⟩) (by simp)
  -- Step 5: the endpoints `0` and `1` of `I` both sit over `b` in `U i₀`.
  have hmem : ∀ x : ℝ, ∀ hx : x ∈ Set.Icc (0 : ℝ) 1, ∀ hM : ((b, x) : Ordinal.{0} × ℝ) ∈ DowkerM,
      (⟨(b, x), hM⟩ : ↥DowkerM) ∈ U i₀ := by
    intro x hx hM
    obtain ⟨p, hpt, hpj, hxp⟩ := hall x hx
    have := hUU p ⟨(b, x), hM⟩ (tail_subset_tail (hAle p hpt) hb) (by
      simpa [Real.dist_eq, abs_sub_comm] using hxp)
    rwa [hpj] at this
  have hz0 := hmem 0 ⟨le_rfl, zero_le_one⟩ (mem_DowkerM_zero hb.2)
  have hz1 := hmem 1 ⟨zero_le_one, le_rfl⟩ (mem_DowkerM_one hb.2)
  rcases href i₀ with h | h
  · exact absurd (h hz1) (by simp [O₀])
  · exact absurd (h hz0) (by simp [O₁])

/-! ### `βM` -/

/-- The Stone–Čech extension `βM → I` of the second-coordinate map `DartLean.R_68.proj`. -/
noncomputable def betaProj : StoneCech ↥DowkerM → unitInterval := stoneCechExtend continuous_proj

theorem continuous_betaProj : Continuous betaProj := continuous_stoneCechExtend _

@[simp] theorem betaProj_stoneCechUnit (z : ↥DowkerM) : betaProj (stoneCechUnit z) = proj z :=
  stoneCechExtend_stoneCechUnit _ z

/-- **`βM` is not zero-dimensional**: the clopen subsets of the Stone–Čech compactification of
Dowker's space `M` are not a base of its topology.  Otherwise `βM`, being compact Hausdorff,
would be profinite, and the open cover `{βp < 1}, {βp > 0}` could be refined to a finite
pairwise-disjoint clopen cover, whose pullback along `stoneCechUnit` is exactly the family ruled
out by `not_exists_disjoint_open_refinement`. -/
theorem not_isTopologicalBasis_clopens_stoneCech :
    ¬ TopologicalSpace.IsTopologicalBasis {s : Set (StoneCech ↥DowkerM) | IsClopen s} := by
  intro hbasis
  -- a clopen base separates points, so `βM` would be profinite
  have hts : TotallySeparatedSpace (StoneCech ↥DowkerM) := by
    rw [totallySeparatedSpace_iff_exists_isClopen]
    intro x y hxy
    obtain ⟨s, hs, hxs, hsub⟩ :=
      hbasis.exists_subset_of_mem_open (by simpa using hxy) isOpen_compl_singleton
    exact ⟨s, hs, hxs, fun hy => (hsub hy) rfl⟩
  -- the two-element open cover of `βM`
  have hA₀ : IsOpen (betaProj ⁻¹' {s : unitInterval | (s : ℝ) < 1}) :=
    (isOpen_lt continuous_induced_dom continuous_const).preimage continuous_betaProj
  have hA₁ : IsOpen (betaProj ⁻¹' {s : unitInterval | 0 < (s : ℝ)}) :=
    (isOpen_lt continuous_const continuous_induced_dom).preimage continuous_betaProj
  set A : Bool → Opens (StoneCech ↥DowkerM) := fun b =>
    if b then ⟨_, hA₀⟩ else ⟨_, hA₁⟩ with hAdef
  have hAcov : IsOpenCover A := by
    refine TopologicalSpace.IsOpenCover.mk (Opens.ext ?_)
    refine Set.eq_univ_of_forall fun x => ?_
    simp only [Opens.coe_iSup, Set.mem_iUnion]
    rcases lt_or_ge ((betaProj x : ℝ)) 1 with h | h
    · exact ⟨true, by simpa [hAdef] using h⟩
    · exact ⟨false, by simpa [hAdef] using lt_of_lt_of_le zero_lt_one h⟩
  obtain ⟨n, W, hW, hWcov, hWdisj⟩ := hAcov.exists_finite_nonempty_disjoint_clopen_cover
  refine not_exists_disjoint_open_refinement (fun i => stoneCechUnit ⁻¹' (W i : Set _)) ?_ ?_ ?_ ?_
  · exact fun i => (W i).isClopen.isOpen.preimage continuous_stoneCechUnit
  · intro z
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hWcov (Set.mem_univ (stoneCechUnit z)))
    exact ⟨i, hi⟩
  · intro i j hij
    have hd : Disjoint ((W i : Set (StoneCech ↥DowkerM))) ((W j : Set (StoneCech ↥DowkerM))) := by
      rw [Set.disjoint_iff_inter_eq_empty, ← Clopens.coe_inf, disjoint_iff.1 (hWdisj hij),
        Clopens.coe_bot]
    exact Disjoint.preimage stoneCechUnit hd
  · intro i
    obtain ⟨-, b, hb⟩ := hW i
    cases b with
    | true =>
      refine Or.inl fun z hz => ?_
      have h : (betaProj (stoneCechUnit z) : ℝ) < 1 := hb hz
      rw [betaProj_stoneCechUnit] at h
      exact h
    | false =>
      refine Or.inr fun z hz => ?_
      have h : 0 < (betaProj (stoneCechUnit z) : ℝ) := hb hz
      rw [betaProj_stoneCechUnit] at h
      exact h

/-! ### Transfer along a homeomorphism

Only needed to move the witness between universes: `↥DowkerM` lives in `Type 1` (because
`Ordinal.{0} : Type 1`), while DaRT's parameter for `RING_000068` is a space in an arbitrary
universe, so the witness is used through `ULift.{u} (Shrink.{0} ↥DowkerM)`. -/

/-- Having a base of clopen sets transports along a homeomorphism. -/
theorem isTopologicalBasis_clopens_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y)
    (h : TopologicalSpace.IsTopologicalBasis {s : Set Y | IsClopen s}) :
    TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.isOpen) ?_
  intro x U hxU hU
  obtain ⟨V, hV, hxV, hVU⟩ :=
    h.exists_subset_of_mem_open (Set.mem_image_of_mem e hxU) (e.isOpenMap U hU)
  refine ⟨e ⁻¹' V, hV.preimage e.continuous, hxV, fun y hy => ?_⟩
  obtain ⟨z, hz, hez⟩ := hVU hy
  rwa [← e.injective hez]

/-- The Stone–Čech compactification is functorial: a homeomorphism `X ≃ₜ Y` induces a
homeomorphism `βX ≃ₜ βY`. -/
noncomputable def homeomorphStoneCech {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : StoneCech X ≃ₜ StoneCech Y where
  toFun := stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)
  invFun := stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)
  left_inv := by
    have h : (stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)) ∘
        (stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)) = id := by
      refine stoneCech_hom_ext
        ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_id ?_
      funext x
      simp
    exact fun x => congrFun h x
  right_inv := by
    have h : (stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)) ∘
        (stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)) = id := by
      refine stoneCech_hom_ext
        ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_id ?_
      funext x
      simp
    exact fun x => congrFun h x
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := continuous_stoneCechExtend _

end R_68
end DartLean
