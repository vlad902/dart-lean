module

public import Mathlib.Topology.Separation.CompletelyRegular
public import DartLean.Slop.Rings.R_68.OmegaOneTailCover
public import DartLean.Slop.Rings.R_68.RationalCosetFamily

@[expose] public section

/-!
# Dowker's zero-dimensional space `M`

C. H. Dowker, *Local dimension of normal spaces*, Quart. J. Math. Oxford (2) **6** (1955),
101–120, §6, pp. 114–117.  On p. 115 Dowker defines, verbatim:

> **Example M.** Let `M` be the subspace of the product space `T × I` consisting of those pairs
> `(α, p)` for which `p ∉ ⋃_{β ⩾ α} Q_β`.

Here `T` is the space of countable ordinals (`DartLean.Slop.Rings.R_68.OmegaOneTailCover`) and `Q_β`,
`β ∈ T`, are `ℵ₁` distinct congruence classes of `I = [0,1]` modulo the rationals
(`DartLean.Slop.Rings.R_68.RationalCosetFamily`).  Note the union is over `β ⩾ α`, **non-strict**; we follow
Dowker literally (Gillman–Jerison 16M uses the strict variant, which is a different but equivalent
presentation).

`M` is carried as the subset `DowkerM : Set (Ordinal.{0} × ℝ)` of the product of `Ordinal` (order
topology) with `ℝ`, and topologized as a subtype.  This is legitimate because `T = Set.Iio ω₁` is
*open* in `Ordinal`, so the subspace topology of `T` agrees with its order topology, and
`↥DowkerM` is a subspace of `T × I` exactly as Dowker asks.

## Zero-dimensionality (Dowker [6.4], p. 116)

`M` has a base of clopen sets: over a neighbourhood `K` of `α` inside `Set.Iic α` (an interval
`(γ, α]` if `α` is a limit, the singleton `{α}` otherwise), and between two points `a, b ∈ Q α`,
the box `K ×ˢ (a, b)` meets `M` in a set which is *also* `K ×ˢ [a, b]` intersected with `M`: a
point `(β, p)` of `M` lying over `K` has `β ≤ α`, so `p ∉ Q α` by the defining condition, so
`p ≠ a` and `p ≠ b`.  Hence the box is both open and closed in `M`.  Since each `Q α` is dense in
`[0,1]`, such boxes form a base.

## Main definitions and results

* `DartLean.R_68.DowkerM` — Dowker's space, with `mem_DowkerM_iff`, `notMem_Q_of_mem` and
  the coordinate lemmas;
* `DartLean.R_68.mem_DowkerM_of_rat` — every rational level of `[0,1]` is contained in `M`;
* `DartLean.R_68.exists_tail_prod_singleton_subset` — every `p ∈ [0,1]` lies over a whole tail
  of `T` (the input to Dowker [6.2]);
* `DartLean.R_68.isClopen_box`, `DartLean.R_68.isClopen_box_Ioc` — the clopen boxes;
* `DartLean.R_68.exists_isClopen_subset_of_isOpen`,
  `DartLean.R_68.isTopologicalBasis_clopens` — zero-dimensionality, Dowker [6.4];
* instances `CompletelyRegularSpace ↥DowkerM`, `T35Space ↥DowkerM` (needed to embed `M` into
  `βM`), and `DartLean.R_68.proj` — the continuous second-coordinate map `M → [0,1]`.
-/

namespace DartLean
namespace R_68

open Order Set
open scoped Ordinal

/-- **Dowker's space `M`** (*Local dimension of normal spaces*, p. 115): the subspace of `T × I`
consisting of the pairs `(α, p)` with `p ∉ ⋃_{β ⩾ α} Q_β`. -/
def DowkerM : Set (Ordinal.{0} × ℝ) :=
  {z | z.1 < ω₁ ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ σ : Ordinal.{0}, z.1 ≤ σ → σ < ω₁ →
    z.2 ∉ R_68.Q σ}

theorem mem_DowkerM_iff {z : Ordinal.{0} × ℝ} :
    z ∈ DowkerM ↔ z.1 < ω₁ ∧ z.2 ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ σ : Ordinal.{0}, z.1 ≤ σ → σ < ω₁ → z.2 ∉ R_68.Q σ := Iff.rfl

theorem mk_mem_DowkerM_iff {α : Ordinal.{0}} {p : ℝ} :
    (α, p) ∈ DowkerM ↔ α < ω₁ ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∀ σ : Ordinal.{0}, α ≤ σ → σ < ω₁ → p ∉ R_68.Q σ := Iff.rfl

theorem fst_lt_omega_one_of_mem {z : Ordinal.{0} × ℝ} (hz : z ∈ DowkerM) : z.1 < ω₁ := hz.1

theorem snd_mem_Icc_of_mem {z : Ordinal.{0} × ℝ} (hz : z ∈ DowkerM) :
    z.2 ∈ Set.Icc (0 : ℝ) 1 := hz.2.1

/-- The defining condition of `M`: the real coordinate of a point of `M` avoids `Q σ` for every
countable `σ` at least as large as its ordinal coordinate. -/
theorem notMem_Q_of_mem {z : Ordinal.{0} × ℝ} (hz : z ∈ DowkerM) {σ : Ordinal.{0}}
    (hσ : z.1 ≤ σ) (hσ' : σ < ω₁) : z.2 ∉ R_68.Q σ := hz.2.2 σ hσ hσ'

/-- Every rational level of `[0,1]` lies entirely in `M`: since no `Q σ` contains a rational,
`(β, q) ∈ M` for *every* countable ordinal `β`. -/
theorem mem_DowkerM_of_rat (q : ℚ) (hq : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1) {β : Ordinal.{0}}
    (hβ : β < ω₁) : (β, (q : ℝ)) ∈ DowkerM :=
  ⟨hβ, hq, fun σ _ hσ => R_68.rat_notMem_Q σ hσ q⟩

theorem zero_mem_DowkerM : ((0 : Ordinal.{0}), (0 : ℝ)) ∈ DowkerM := by
  have h : ((0 : ℚ) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  simpa using mem_DowkerM_of_rat 0 h
    (β := 0) (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)

theorem DowkerM_nonempty : DowkerM.Nonempty := ⟨_, zero_mem_DowkerM⟩

instance : Nonempty ↥DowkerM := ⟨⟨_, zero_mem_DowkerM⟩⟩

/-- Every `p ∈ [0,1]` lies over a whole tail of `T`: since `p` belongs to at most one class
`Q σ` with `σ < ω₁`, all pairs `(α, p)` with `α` past that `σ` are in `M`.  This is the input to
Dowker [6.2]. -/
theorem exists_tail_forall_mem_DowkerM {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ β : Ordinal.{0}, β < ω₁ ∧ ∀ α ∈ tail β, (α, p) ∈ DowkerM := by
  by_cases hex : ∃ σ : Ordinal.{0}, σ < ω₁ ∧ p ∈ R_68.Q σ
  · obtain ⟨σ, hσ, hpσ⟩ := hex
    refine ⟨σ, hσ, fun α hα => ⟨hα.2, hp, fun τ hτ hτ' hpτ => ?_⟩⟩
    have : τ = σ := R_68.subsingleton_setOf_mem_Q p ⟨hτ', hpτ⟩ ⟨hσ, hpσ⟩
    exact absurd (this ▸ hτ) (not_le.2 hα.1)
  · push Not at hex
    exact ⟨0, Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one,
      fun α hα => ⟨hα.2, hp, fun τ _ hτ' => hex τ hτ'⟩⟩

/-- Product form of `exists_tail_forall_mem_DowkerM`: each level `[0,1] ∋ p` contains a tail
`T^β × {p}` of `M`. -/
theorem exists_tail_prod_singleton_subset {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∃ β : Ordinal.{0}, β < ω₁ ∧ tail β ×ˢ ({p} : Set ℝ) ⊆ DowkerM := by
  obtain ⟨β, hβ, h⟩ := exists_tail_forall_mem_DowkerM hp
  refine ⟨β, hβ, ?_⟩
  rintro ⟨α, x⟩ ⟨hα, hx⟩
  rw [Set.mem_singleton_iff] at hx
  subst hx
  exact h α hα

/-! ### Clopen intervals of ordinals -/

/-- Half-open intervals of ordinals are clopen: `(γ, δ] = (γ, δ+1)` is open, and its complement
`(-∞, γ+1) ∪ (δ, ∞)` is open too. -/
theorem isClopen_Ioc (γ δ : Ordinal.{0}) : IsClopen (Set.Ioc γ δ) := by
  constructor
  · rw [← isOpen_compl_iff]
    have h : (Set.Ioc γ δ)ᶜ = Set.Iio (succ γ) ∪ Set.Ioi δ := by
      ext x
      simp only [Set.mem_compl_iff, Set.mem_Ioc, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        Order.lt_succ_iff, not_and_or, not_lt, not_le]
    rw [h]
    exact isOpen_Iio.union isOpen_Ioi
  · have h : Set.Ioc γ δ = Set.Ioo γ (succ δ) := by
      ext x
      simp
    rw [h]
    exact isOpen_Ioo

/-- A non-limit ordinal is an isolated point, so `{α}` is clopen there. -/
theorem isClopen_singleton_of_not_isSuccLimit {α : Ordinal.{0}} (h : ¬ IsSuccLimit α) :
    IsClopen ({α} : Set Ordinal.{0}) :=
  ⟨isClosed_singleton, SuccOrder.isOpen_singleton_iff.2 h⟩

/-! ### The clopen boxes of `M` -/

/-- The box of `M` lying over an ordinal set `K` with real coordinate in `(a, b)`. -/
def box (K : Set Ordinal.{0}) (a b : ℝ) : Set ↥DowkerM :=
  Subtype.val ⁻¹' (K ×ˢ Set.Ioo a b)

theorem mem_box_iff {K : Set Ordinal.{0}} {a b : ℝ} {z : ↥DowkerM} :
    z ∈ box K a b ↔ (z : Ordinal.{0} × ℝ).1 ∈ K ∧ (z : Ordinal.{0} × ℝ).2 ∈ Set.Ioo a b :=
  Iff.rfl

theorem coe_box (K : Set Ordinal.{0}) (a b : ℝ) :
    Subtype.val '' box K a b = (K ×ˢ Set.Ioo a b) ∩ DowkerM := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, w.property⟩
  · rintro ⟨hz, hzM⟩
    exact ⟨⟨z, hzM⟩, hz, rfl⟩

/-- **The clopen boxes of `M`.**  If `K` is a clopen set of ordinals lying below some `δ < ω₁`,
and each of `a`, `b` either belongs to `Q δ` or lies outside `[0,1]`, then the box of `M` over `K`
with real coordinate in `(a, b)` is clopen in `M`: over `K` the real coordinate of a point of `M`
avoids `Q δ` and lies in `[0,1]`, hence differs from `a` and from `b`, so the *open* box
`K ×ˢ (a, b)` and the *closed* box `K ×ˢ [a, b]` cut out the same subset of `M`. -/
theorem isClopen_box {K : Set Ordinal.{0}} (hK : IsClopen K) {δ : Ordinal.{0}} (hδ : δ < ω₁)
    (hKδ : ∀ β ∈ K, β ≤ δ) {a b : ℝ} (ha : a ∈ R_68.Q δ ∨ a ∉ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ R_68.Q δ ∨ b ∉ Set.Icc (0 : ℝ) 1) : IsClopen (box K a b) := by
  have key : box K a b = Subtype.val ⁻¹' (K ×ˢ Set.Icc a b) := by
    ext z
    refine ⟨fun hz => ⟨hz.1, Set.Ioo_subset_Icc_self hz.2⟩, fun hz => ⟨hz.1, ?_, ?_⟩⟩
    · refine lt_of_le_of_ne hz.2.1 fun hEq => ?_
      have hQ : (z : Ordinal.{0} × ℝ).2 ∉ R_68.Q δ :=
        notMem_Q_of_mem z.property (hKδ _ hz.1) hδ
      rcases ha with ha | ha
      · exact hQ (hEq ▸ ha)
      · exact ha (hEq ▸ snd_mem_Icc_of_mem z.property)
    · refine lt_of_le_of_ne hz.2.2 fun hEq => ?_
      have hQ : (z : Ordinal.{0} × ℝ).2 ∉ R_68.Q δ :=
        notMem_Q_of_mem z.property (hKδ _ hz.1) hδ
      rcases hb with hb | hb
      · exact hQ (hEq ▸ hb)
      · exact hb (hEq ▸ snd_mem_Icc_of_mem z.property)
  constructor
  · rw [key]
    exact (hK.isClosed.prod isClosed_Icc).preimage continuous_subtypeVal
  · exact (hK.isOpen.prod isOpen_Ioo).preimage continuous_subtypeVal

/-- The special case of `isClopen_box` in Dowker's own shape: for `γ < δ < ω₁` and
`a, b ∈ Q δ`, the set `((γ, δ] × (a, b)) ∩ M` is clopen in `M`. -/
theorem isClopen_box_Ioc {γ δ : Ordinal.{0}} (hδ : δ < ω₁) {a b : ℝ}
    (ha : a ∈ R_68.Q δ) (hb : b ∈ R_68.Q δ) :
    IsClopen (box (Set.Ioc γ δ) a b) :=
  isClopen_box (isClopen_Ioc γ δ) hδ (fun _ hβ => hβ.2) (Or.inl ha) (Or.inl hb)

/-! ### Zero-dimensionality (Dowker [6.4], p. 116) -/

/-- Auxiliary step: a clopen neighbourhood of `α` inside a given open set `A`, contained in
`Set.Iic α`. -/
theorem exists_isClopen_Iic_subset {A : Set Ordinal.{0}} (hA : IsOpen A) {α : Ordinal.{0}}
    (hαA : α ∈ A) : ∃ K : Set Ordinal.{0}, IsClopen K ∧ α ∈ K ∧ K ⊆ A ∧ ∀ β ∈ K, β ≤ α := by
  by_cases hlim : IsSuccLimit α
  · obtain ⟨γ, hγ, hsub⟩ := exists_Ioc_subset_of_isSuccLimit hA hαA hlim
    exact ⟨Set.Ioc γ α, isClopen_Ioc γ α, ⟨hγ, le_rfl⟩, hsub, fun _ hβ => hβ.2⟩
  · refine ⟨{α}, isClopen_singleton_of_not_isSuccLimit hlim, rfl,
      Set.singleton_subset_iff.2 hαA, ?_⟩
    rintro β rfl
    exact le_rfl

/-- **Dowker [6.4]**, p. 116: `M` is zero-dimensional — every neighbourhood of a point of `M`
contains a clopen neighbourhood of that point. -/
theorem exists_isClopen_subset_of_isOpen {U : Set ↥DowkerM} (hU : IsOpen U) {z : ↥DowkerM}
    (hz : z ∈ U) : ∃ V : Set ↥DowkerM, IsClopen V ∧ z ∈ V ∧ V ⊆ U := by
  obtain ⟨⟨α, p⟩, hzM⟩ := z
  obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
  have hαp : ((α, p) : Ordinal.{0} × ℝ) ∈ W := hz
  obtain ⟨A, B, hA, hB, hαA, hpB, hABW⟩ := isOpen_prod_iff.1 hW α p hαp
  have hα : α < ω₁ := hzM.1
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := hzM.2.1
  -- the ordinal side
  obtain ⟨K, hKclopen, hKα, hKA, hKle⟩ := exists_isClopen_Iic_subset hA hαA
  -- the real side: `ε`-control
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB p hpB
  rw [Real.ball_eq_Ioo] at hball
  obtain ⟨a, ha, hap, halow⟩ : ∃ a : ℝ, (a ∈ R_68.Q α ∨ a ∉ Set.Icc (0 : ℝ) 1) ∧ a < p ∧
      ∀ x : ℝ, 0 ≤ x → a < x → p - ε < x := by
    rcases eq_or_lt_of_le hp.1 with h0 | h0
    · exact ⟨-1, Or.inr (by norm_num), by linarith, fun x hx _ => by linarith⟩
    · obtain ⟨a, haQ, ha1, ha2⟩ := R_68.exists_mem_Q_mem_Ioo α
        (a := max 0 (p - ε)) (b := p) (le_max_left _ _)
        (max_lt h0 (by linarith)) hp.2
      exact ⟨a, Or.inl haQ, ha2, fun x _ hax => by
        have : p - ε ≤ max 0 (p - ε) := le_max_right _ _
        linarith⟩
  obtain ⟨b, hb, hpb, hbhigh⟩ : ∃ b : ℝ, (b ∈ R_68.Q α ∨ b ∉ Set.Icc (0 : ℝ) 1) ∧ p < b ∧
      ∀ x : ℝ, x ≤ 1 → x < b → x < p + ε := by
    rcases eq_or_lt_of_le hp.2 with h1 | h1
    · exact ⟨2, Or.inr (by norm_num), by linarith, fun x hx _ => by linarith⟩
    · obtain ⟨b, hbQ, hb1, hb2⟩ := R_68.exists_mem_Q_mem_Ioo α
        (a := p) (b := min 1 (p + ε)) hp.1 (lt_min h1 (by linarith)) (min_le_left _ _)
      exact ⟨b, Or.inl hbQ, hb1, fun x _ hxb => by
        have : min 1 (p + ε) ≤ p + ε := min_le_right _ _
        linarith⟩
  refine ⟨box K a b, isClopen_box hKclopen hα hKle ha hb, ⟨hKα, hap, hpb⟩, ?_⟩
  rintro ⟨⟨β, x⟩, hxM⟩ ⟨hβK, hxa, hxb⟩
  have hx : x ∈ Set.Icc (0 : ℝ) 1 := hxM.2.1
  exact hABW ⟨hKA hβK, hball ⟨halow x hx.1 hxa, hbhigh x hx.2 hxb⟩⟩

/-- **Dowker [6.4]**, p. 116, basis form: the clopen subsets of `M` form a base of its
topology. -/
theorem isTopologicalBasis_clopens :
    TopologicalSpace.IsTopologicalBasis {s : Set ↥DowkerM | IsClopen s} :=
  TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun _ hs => hs.isOpen)
    fun _ _ hxU hU => by
      obtain ⟨V, hV, hxV, hVU⟩ := exists_isClopen_subset_of_isOpen hU hxU
      exact ⟨V, hV, hxV, hVU⟩

/-! ### Separation

`M` is Hausdorff as a subspace of the product of two linearly ordered spaces, and completely
regular because it has a base of clopen sets; hence it is a `T35Space` and embeds in its
Stone–Čech compactification. -/

instance : CompletelyRegularSpace ↥DowkerM :=
  have : ZeroDimensionalSpace ↥DowkerM :=
    zeroDimensionalSpace_iff_isTopologicalBasis_isClopen.mpr isTopologicalBasis_clopens
  inferInstance

instance : T35Space ↥DowkerM where

/-- The second-coordinate map `M → [0,1]`, Dowker's `p`. -/
def proj : ↥DowkerM → unitInterval := fun z => ⟨(z : Ordinal.{0} × ℝ).2, z.property.2.1⟩

@[simp] theorem proj_coe (z : ↥DowkerM) : (proj z : ℝ) = (z : Ordinal.{0} × ℝ).2 := rfl

theorem continuous_proj : Continuous proj :=
  (continuous_subtypeVal.snd).subtype_mk _

/-- `M` is small: it injects into `[0, ω₁) × ℝ`, so it has a homeomorphic copy in `Type`
(`Shrink.{0} ↥DowkerM`) even though `↥DowkerM : Type 1`. -/
instance : Small.{0} ↥DowkerM :=
  small_of_injective (f := fun z : ↥DowkerM =>
      ((⟨(z : Ordinal.{0} × ℝ).1, z.property.1⟩ : Set.Iio ω₁), (z : Ordinal.{0} × ℝ).2))
    fun z w h => by
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (Prod.ext (congrArg Subtype.val h.1) h.2)

end R_68
end DartLean
