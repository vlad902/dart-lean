module

public import Mathlib.Data.Set.Image

@[expose] public section

/-! # Tame subsets of a linear order

We call an order embedding `f : Y → Z` *tame* if its gap at every limit cut of `Y` is empty
and its gap at every jump cut (and at both ends) is open (nonempty, no min, no max). Every
condition only concerns the image `T = f(Y)`, so we state it for sets, pointwise and without cuts:

* `TameIn K T` (`T ⊆ K`, all quantifiers relative to the region `K`): every `t ∈ T` has a `T`-free
  interval `(t, z]` above and `[z, t)` below; every `x ∈ K ∖ T` has `T`-free intervals `[x, z]`
  above and below (the gaps have no endpoints); and every `x ∈ K ∖ T` satisfies `NoLimitAt T x`
  (the points of `T` below `x` have a max or those above have a min, or one side is empty: no gap
  at a limit cut).
* `BotOpen K T`, `TopOpen K T`: the end gaps are nonempty.
* `IsTameSet T`: tame in the whole order with both end gaps open (the image condition of `𝒞`).

Main results:

* `IsTameSet.image` (strengthened form): if `range g` is a tame set and `T` has no limit gaps then
  `g '' T` is a tame set. In particular tame embeddings compose, and `b^G_κ = G ∘ (id, κ)` is tame
  since the inner map only needs `NoLimitAt`.
* `isTameSet_of_decomp` (the gluing step of `exists_C_comp_eq` and **(M3)**): a set `T ⊇ P` is a
  tame set if `P` has `P`-free intervals on both sides of each point, `T` is tame in every
  component of the complement of `P` with the end gaps prescribed by the shape of `P` next to that
  component, and the complement of `P` meets both ends.
-/

namespace DartLean

namespace R_101578

open Set

variable {β γ : Type*} [LinearOrder β] [LinearOrder γ]

/-- No gap of `T` at a limit cut contains `x`. -/
def NoLimitAt (T : Set β) (x : β) : Prop :=
  (∃ t ∈ T, t < x ∧ ∀ s ∈ T, s < x → s ≤ t) ∨ (∃ t ∈ T, x < t ∧ ∀ s ∈ T, x < s → t ≤ s) ∨
    (∀ s ∈ T, x < s) ∨ (∀ s ∈ T, s < x)

/-- `T` is tame inside the region `K`. -/
structure TameIn (K T : Set β) : Prop where
  subset : T ⊆ K
  above : ∀ t ∈ T, ∃ z ∈ K, t < z ∧ ∀ s ∈ T, s ≤ t ∨ z < s
  below : ∀ t ∈ T, ∃ z ∈ K, z < t ∧ ∀ s ∈ T, t ≤ s ∨ s < z
  gapAbove : ∀ x ∈ K, x ∉ T → ∃ z ∈ K, x < z ∧ ∀ s ∈ T, s < x ∨ z < s
  gapBelow : ∀ x ∈ K, x ∉ T → ∃ z ∈ K, z < x ∧ ∀ s ∈ T, x < s ∨ s < z
  noLimit : ∀ x ∈ K, x ∉ T → NoLimitAt T x

/-- The bottom end gap of `T` inside `K` is nonempty. -/
def BotOpen (K T : Set β) : Prop := ∃ z ∈ K, ∀ s ∈ T, z < s

/-- The top end gap of `T` inside `K` is nonempty. -/
def TopOpen (K T : Set β) : Prop := ∃ z ∈ K, ∀ s ∈ T, s < z

/-- `T` is tame with both end gaps open: the image condition of `𝒞`. -/
structure IsTameSet (T : Set β) : Prop where
  tameIn : TameIn univ T
  bot : BotOpen univ T
  top : TopOpen univ T

namespace IsTameSet

variable {T : Set β}

theorem above (h : IsTameSet T) {t : β} (ht : t ∈ T) : ∃ z, t < z ∧ ∀ s ∈ T, s ≤ t ∨ z < s :=
  let ⟨z, _, h⟩ := h.tameIn.above t ht; ⟨z, h⟩

theorem below (h : IsTameSet T) {t : β} (ht : t ∈ T) : ∃ z, z < t ∧ ∀ s ∈ T, t ≤ s ∨ s < z :=
  let ⟨z, _, h⟩ := h.tameIn.below t ht; ⟨z, h⟩

theorem gapAbove (h : IsTameSet T) {x : β} (hx : x ∉ T) :
    ∃ z, x < z ∧ ∀ s ∈ T, s < x ∨ z < s :=
  let ⟨z, _, h⟩ := h.tameIn.gapAbove x trivial hx; ⟨z, h⟩

theorem gapBelow (h : IsTameSet T) {x : β} (hx : x ∉ T) :
    ∃ z, z < x ∧ ∀ s ∈ T, x < s ∨ s < z :=
  let ⟨z, _, h⟩ := h.tameIn.gapBelow x trivial hx; ⟨z, h⟩

theorem noLimit (h : IsTameSet T) {x : β} (hx : x ∉ T) : NoLimitAt T x :=
  h.tameIn.noLimit x trivial hx

theorem exists_notMem (h : IsTameSet T) : ∃ x, x ∉ T :=
  let ⟨z, _, hz⟩ := h.bot; ⟨z, fun hzT => lt_irrefl z (hz z hzT)⟩

end IsTameSet

/-- `NoLimitAt` transfers along a strictly monotone map. -/
theorem NoLimitAt.image {g : β → γ} (hg : StrictMono g) {T : Set β} {x : β}
    (h : NoLimitAt T x) : NoLimitAt (g '' T) (g x) := by
  rcases h with ⟨t, ht, htx, hmax⟩ | ⟨t, ht, htx, hmin⟩ | h | h
  · refine Or.inl ⟨g t, mem_image_of_mem g ht, hg htx, ?_⟩
    rintro _ ⟨s, hs, rfl⟩ hsx
    exact hg.monotone (hmax s hs (hg.lt_iff_lt.mp hsx))
  · refine Or.inr (Or.inl ⟨g t, mem_image_of_mem g ht, hg htx, ?_⟩)
    rintro _ ⟨s, hs, rfl⟩ hsx
    exact hg.monotone (hmin s hs (hg.lt_iff_lt.mp hsx))
  · exact Or.inr (Or.inr (Or.inl (by rintro _ ⟨s, hs, rfl⟩; exact hg (h s hs))))
  · exact Or.inr (Or.inr (Or.inr (by rintro _ ⟨s, hs, rfl⟩; exact hg (h s hs))))

/-- If `range g` is a tame
set and `T` has no gap at a limit cut, then `g '' T` is a tame set. -/
theorem IsTameSet.image {g : β → γ} (hg : StrictMono g) (hG : IsTameSet (range g)) {T : Set β}
    (hT : ∀ x ∉ T, NoLimitAt T x) : IsTameSet (g '' T) := by
  have hsub : g '' T ⊆ range g := image_subset_range g T
  refine ⟨⟨subset_univ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨z, hz, h⟩ := hG.above (mem_range_self t)
    exact ⟨z, trivial, hz, fun s hs => h s (hsub hs)⟩
  · rintro _ ⟨t, -, rfl⟩
    obtain ⟨z, hz, h⟩ := hG.below (mem_range_self t)
    exact ⟨z, trivial, hz, fun s hs => h s (hsub hs)⟩
  · intro w _ hw
    by_cases hwr : w ∈ range g
    · obtain ⟨z, rfl⟩ := hwr
      have hzT : z ∉ T := fun h => hw (mem_image_of_mem g h)
      obtain ⟨w', hw', h⟩ := hG.above (mem_range_self z)
      refine ⟨w', trivial, hw', ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases h (g t) (mem_range_self t) with h | h
      · exact Or.inl (lt_of_le_of_ne h fun he => hzT (hg.injective he ▸ ht))
      · exact Or.inr h
    · obtain ⟨w', hw', h⟩ := hG.gapAbove hwr
      exact ⟨w', trivial, hw', fun s hs => h s (hsub hs)⟩
  · intro w _ hw
    by_cases hwr : w ∈ range g
    · obtain ⟨z, rfl⟩ := hwr
      have hzT : z ∉ T := fun h => hw (mem_image_of_mem g h)
      obtain ⟨w', hw', h⟩ := hG.below (mem_range_self z)
      refine ⟨w', trivial, hw', ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases h (g t) (mem_range_self t) with h | h
      · exact Or.inl (lt_of_le_of_ne h fun he => hzT (hg.injective he.symm ▸ ht))
      · exact Or.inr h
    · obtain ⟨w', hw', h⟩ := hG.gapBelow hwr
      exact ⟨w', trivial, hw', fun s hs => h s (hsub hs)⟩
  · intro w _ hw
    by_cases hwr : w ∈ range g
    · obtain ⟨z, rfl⟩ := hwr
      exact (hT z fun h => hw (mem_image_of_mem g h)).image hg
    · rcases hG.noLimit hwr with ⟨_, ⟨z, rfl⟩, hzw, hmax⟩ | ⟨_, ⟨z, rfl⟩, hzw, hmin⟩ | h | h
      · -- `g z` is the largest point of `range g` below `w`
        have key : ∀ y, g y < w ↔ y ≤ z := fun y =>
          ⟨fun h => hg.le_iff_le.mp (hmax _ (mem_range_self y) h),
            fun h => lt_of_le_of_lt (hg.monotone h) hzw⟩
        have key' : ∀ y, w < g y ↔ z < y := fun y =>
          ⟨fun h => lt_of_not_ge fun hle => (not_lt.mpr h.le) ((key y).mpr hle),
            fun h => lt_of_not_ge fun hle => (not_le.mpr h)
              ((key y).mp (lt_of_le_of_ne hle fun he => hwr ⟨y, he⟩))⟩
        have key'' : ∀ y, w < g y ∨ g y < w := fun y =>
          (lt_or_gt_of_ne fun he => hwr ⟨y, he⟩).symm
        by_cases hzT : z ∈ T
        · refine Or.inl ⟨g z, mem_image_of_mem g hzT, hzw, ?_⟩
          rintro _ ⟨s, -, rfl⟩ hs
          exact hg.monotone ((key s).mp hs)
        rcases hT z hzT with ⟨t, ht, htz, hm⟩ | ⟨t, ht, htz, hm⟩ | h | h
        · refine Or.inl ⟨g t, mem_image_of_mem g ht, (key t).mpr htz.le, ?_⟩
          rintro _ ⟨s, hs, rfl⟩ hsw
          have := (key s).mp hsw
          exact hg.monotone (hm s hs (lt_of_le_of_ne this fun he => hzT (he ▸ hs)))
        · refine Or.inr (Or.inl ⟨g t, mem_image_of_mem g ht, (key' t).mpr htz, ?_⟩)
          rintro _ ⟨s, hs, rfl⟩ hsw
          exact hg.monotone (hm s hs ((key' s).mp hsw))
        · refine Or.inr (Or.inr (Or.inl ?_))
          rintro _ ⟨s, hs, rfl⟩
          exact (key' s).mpr (h s hs)
        · refine Or.inr (Or.inr (Or.inr ?_))
          rintro _ ⟨s, hs, rfl⟩
          exact (key s).mpr (h s hs).le
      · -- `g z` is the smallest point of `range g` above `w`
        have key : ∀ y, w < g y ↔ z ≤ y := fun y =>
          ⟨fun h => hg.le_iff_le.mp (hmin _ (mem_range_self y) h),
            fun h => lt_of_lt_of_le hzw (hg.monotone h)⟩
        have key' : ∀ y, g y < w ↔ y < z := fun y =>
          ⟨fun h => lt_of_not_ge fun hle => (not_lt.mpr h.le) ((key y).mpr hle),
            fun h => lt_of_not_ge fun hle => (not_le.mpr h)
              ((key y).mp (lt_of_le_of_ne hle fun he => hwr ⟨y, he.symm⟩))⟩
        by_cases hzT : z ∈ T
        · refine Or.inr (Or.inl ⟨g z, mem_image_of_mem g hzT, hzw, ?_⟩)
          rintro _ ⟨s, -, rfl⟩ hs
          exact hg.monotone ((key s).mp hs)
        rcases hT z hzT with ⟨t, ht, htz, hm⟩ | ⟨t, ht, htz, hm⟩ | h | h
        · refine Or.inl ⟨g t, mem_image_of_mem g ht, (key' t).mpr htz, ?_⟩
          rintro _ ⟨s, hs, rfl⟩ hsw
          exact hg.monotone (hm s hs ((key' s).mp hsw))
        · refine Or.inr (Or.inl ⟨g t, mem_image_of_mem g ht, (key t).mpr htz.le, ?_⟩)
          rintro _ ⟨s, hs, rfl⟩ hsw
          have := (key s).mp hsw
          exact hg.monotone (hm s hs (lt_of_le_of_ne this fun he => hzT (he.symm ▸ hs)))
        · refine Or.inr (Or.inr (Or.inl ?_))
          rintro _ ⟨s, hs, rfl⟩
          exact (key s).mpr (h s hs).le
        · refine Or.inr (Or.inr (Or.inr ?_))
          rintro _ ⟨s, hs, rfl⟩
          exact (key' s).mpr (h s hs)
      · exact Or.inr (Or.inr (Or.inl fun s hs => h s (hsub hs)))
      · exact Or.inr (Or.inr (Or.inr fun s hs => h s (hsub hs)))
  · obtain ⟨z, _, hz⟩ := hG.bot
    exact ⟨z, trivial, fun s hs => hz s (hsub hs)⟩
  · obtain ⟨z, _, hz⟩ := hG.top
    exact ⟨z, trivial, fun s hs => hz s (hsub hs)⟩

/-- Tame embeddings compose. -/
theorem IsTameSet.range_comp {α : Type*} [LinearOrder α] {g : β → γ} {f : α → β}
    (hg : StrictMono g) (hG : IsTameSet (range g)) (hF : ∀ x ∉ range f, NoLimitAt (range f) x) :
    IsTameSet (range (g ∘ f)) := by
  rw [Set.range_comp]; exact hG.image hg hF

/-! ### Components of the complement of a set -/

/-- The component of `x` in the complement of `P`: the points `w` such that every point of `P`
lies strictly on the same side of `w` as of `x`. For `x ∉ P` this is the maximal convex subset of
`Pᶜ` containing `x`. -/
def comp (P : Set β) (x : β) : Set β :=
  {w | ∀ v ∈ P, (x ≤ v → w < v) ∧ (v ≤ x → v < w)}

variable {P : Set β}

theorem self_mem_comp {x : β} (hx : x ∉ P) : x ∈ comp P x := fun _v hv =>
  ⟨fun h => lt_of_le_of_ne h fun he => hx (he ▸ hv),
    fun h => lt_of_le_of_ne h fun he => hx (he.symm ▸ hv)⟩

theorem notMem_of_mem_comp {x w : β} (hw : w ∈ comp P x) : w ∉ P := fun hwP => by
  rcases le_total x w with h | h
  · exact lt_irrefl w ((hw w hwP).1 h)
  · exact lt_irrefl w ((hw w hwP).2 h)

theorem exists_of_notMem_comp {x s : β} (hs : s ∉ comp P x) :
    ∃ v ∈ P, (x ≤ v ∧ v ≤ s) ∨ (s ≤ v ∧ v ≤ x) := by
  simp only [comp, mem_ofPred_eq, not_forall, not_and_or, not_lt] at hs
  obtain ⟨v, hv, h | h⟩ := hs
  · obtain ⟨h1, h2⟩ := h; exact ⟨v, hv, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨h1, h2⟩ := h; exact ⟨v, hv, Or.inr ⟨h2, h1⟩⟩

/-- A point outside the component of `x` lies on one side of the whole component. -/
theorem comp_sep {x z s : β} (hx : x ∉ P) (hz : z ∈ comp P x) (hs : s ∉ comp P x) :
    (x ≤ s → z < s) ∧ (s ≤ x → s < z) := by
  obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hs
  · refine ⟨fun _ => lt_of_lt_of_le ((hz v hv).1 h1) h2, fun h => ?_⟩
    exact absurd (le_antisymm (h2.trans h) h1 ▸ hv) hx
  · refine ⟨fun h => ?_, fun _ => lt_of_le_of_lt h1 ((hz v hv).2 h2)⟩
    exact absurd (le_antisymm h2 (h.trans h1) ▸ hv) hx

theorem comp_eq_of_mem {x w : β} (hw : w ∈ comp P x) : comp P w = comp P x := by
  ext u
  constructor
  · intro hu v hv
    have hxv := hw v hv
    constructor
    · intro h
      have : w < v := hxv.1 h
      exact (hu v hv).1 this.le
    · intro h
      have : v < w := hxv.2 h
      exact (hu v hv).2 this.le
  · intro hu v hv
    have hxv := hu v hv
    have hwv := hw v hv
    constructor
    · intro h
      rcases le_total x v with h' | h'
      · exact hxv.1 h'
      · exact absurd (lt_of_le_of_lt h (hwv.2 h')) (lt_irrefl _)
    · intro h
      rcases le_total x v with h' | h'
      · exact absurd (lt_of_lt_of_le (hwv.1 h') h) (lt_irrefl _)
      · exact hxv.2 h'

theorem mem_comp_comm {x w : β} (hx : x ∉ P) (hw : w ∈ comp P x) : x ∈ comp P w := by
  rw [comp_eq_of_mem hw]; exact self_mem_comp hx

/-- Points between two points of a component lie in it. -/
theorem mem_comp_of_between {x a b u : β} (ha : a ∈ comp P x) (hb : b ∈ comp P x)
    (hau : a ≤ u) (hub : u ≤ b) : u ∈ comp P x := fun v hv =>
  ⟨fun h => lt_of_le_of_lt hub ((hb v hv).1 h), fun h => lt_of_lt_of_le ((ha v hv).2 h) hau⟩

/-- The left shape of `P` next to the component of `x`: the points of `P` below `x` have a max or
there are none. -/
def LeftClosed (P : Set β) (x : β) : Prop :=
  (∃ p ∈ P, p < x ∧ ∀ q ∈ P, q < x → q ≤ p) ∨ ∀ q ∈ P, x < q

/-- The right shape of `P` next to the component of `x`. -/
def RightClosed (P : Set β) (x : β) : Prop :=
  (∃ p ∈ P, x < p ∧ ∀ q ∈ P, x < q → p ≤ q) ∨ ∀ q ∈ P, q < x

/-- **Gluing** (the tameness part of `exists_C_comp_eq` and of (M3)). -/
theorem isTameSet_of_decomp {T : Set β} (hPT : P ⊆ T)
    (hPa : ∀ p ∈ P, ∃ z, p < z ∧ ∀ v ∈ P, v ≤ p ∨ z < v)
    (hPb : ∀ p ∈ P, ∃ z, z < p ∧ ∀ v ∈ P, p ≤ v ∨ v < z)
    (hcomp : ∀ x ∉ P, TameIn (comp P x) (T ∩ comp P x))
    (hbot : ∀ x ∉ P, BotOpen (comp P x) (T ∩ comp P x) ↔ LeftClosed P x)
    (htop : ∀ x ∉ P, TopOpen (comp P x) (T ∩ comp P x) ↔ RightClosed P x)
    (hlow : ∃ x ∉ P, ∀ p ∈ P, x < p) (hhigh : ∃ x ∉ P, ∀ p ∈ P, p < x) : IsTameSet T := by
  -- a point of `T` outside `comp P x` is on one side of it
  have side : ∀ {x z s}, x ∉ P → z ∈ comp P x → s ∈ T → s ∉ comp P x →
      (x < s → z < s) ∧ (s < x → s < z) := fun hx hz _ hs =>
    ⟨fun h => (comp_sep hx hz hs).1 h.le, fun h => (comp_sep hx hz hs).2 h.le⟩
  refine ⟨⟨subset_univ _, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t ht
    by_cases htP : t ∈ P
    · obtain ⟨z, htz, hz⟩ := hPa t htP
      have hzP : z ∉ P := fun h => (hz z h).elim (fun h' => absurd htz (not_lt.mpr h'))
        (lt_irrefl z)
      have hlc : LeftClosed P z := Or.inl ⟨t, htP, htz, fun q hq hqz =>
        (hz q hq).elim id fun h => absurd hqz (not_lt.mpr h.le)⟩
      obtain ⟨z', hz'c, hz'⟩ := (hbot z hzP).mpr hlc
      have htz' : t < z' := ((hz'c t htP).2 htz.le)
      refine ⟨z', trivial, htz', fun s hs => ?_⟩
      by_cases hsP : s ∈ P
      · rcases hz s hsP with h | h
        · exact Or.inl h
        · exact Or.inr ((hz'c s hsP).1 h.le)
      · by_cases hsc : s ∈ comp P z
        · exact Or.inr (hz' s ⟨hs, hsc⟩)
        rcases le_or_gt s t with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rcases lt_or_gt_of_ne (show s ≠ z from fun he => hsc (by rw [he]; exact self_mem_comp hzP)) with
            h' | h'
          · -- `t < s < z`: impossible since `s ∉ comp P z`
            exfalso
            obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
            · exact absurd (lt_of_lt_of_le h' (h1.trans h2)) (lt_irrefl _)
            · rcases hz v hv with h3 | h3
              · exact absurd (lt_of_lt_of_le h h1) (not_lt.mpr h3)
              · exact absurd (lt_of_lt_of_le h3 h2) (lt_irrefl _)
          · exact (side hzP hz'c hs hsc).1 h'
    · obtain ⟨z, hzc, htz, hz⟩ := (hcomp t htP).above t ⟨ht, self_mem_comp htP⟩
      refine ⟨z, trivial, htz, fun s hs => ?_⟩
      by_cases hsc : s ∈ comp P t
      · exact hz s ⟨hs, hsc⟩
      rcases le_or_gt s t with h | h
      · exact Or.inl h
      · exact Or.inr ((side htP hzc hs hsc).1 h)
  · intro t ht
    by_cases htP : t ∈ P
    · obtain ⟨z, hzt, hz⟩ := hPb t htP
      have hzP : z ∉ P := fun h => (hz z h).elim (fun h' => absurd hzt (not_lt.mpr h'))
        (lt_irrefl z)
      have hrc : RightClosed P z := Or.inl ⟨t, htP, hzt, fun q hq hqz =>
        (hz q hq).elim id fun h => absurd hqz (not_lt.mpr h.le)⟩
      obtain ⟨z', hz'c, hz'⟩ := (htop z hzP).mpr hrc
      have htz' : z' < t := ((hz'c t htP).1 hzt.le)
      refine ⟨z', trivial, htz', fun s hs => ?_⟩
      by_cases hsP : s ∈ P
      · rcases hz s hsP with h | h
        · exact Or.inl h
        · exact Or.inr ((hz'c s hsP).2 h.le)
      · by_cases hsc : s ∈ comp P z
        · exact Or.inr (hz' s ⟨hs, hsc⟩)
        rcases le_or_gt t s with h | h
        · exact Or.inl h
        · refine Or.inr ?_
          rcases lt_or_gt_of_ne (show s ≠ z from fun he => hsc (by rw [he]; exact self_mem_comp hzP)) with
            h' | h'
          · exact (side hzP hz'c hs hsc).2 h'
          · exfalso
            obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
            · rcases hz v hv with h3 | h3
              · exact absurd (lt_of_le_of_lt h2 h) (not_lt.mpr h3)
              · exact absurd (lt_of_le_of_lt h1 h3) (lt_irrefl _)
            · exact absurd (lt_of_le_of_lt (h1.trans h2) h') (lt_irrefl _)
    · obtain ⟨z, hzc, hzt, hz⟩ := (hcomp t htP).below t ⟨ht, self_mem_comp htP⟩
      refine ⟨z, trivial, hzt, fun s hs => ?_⟩
      by_cases hsc : s ∈ comp P t
      · exact hz s ⟨hs, hsc⟩
      rcases le_or_gt t s with h | h
      · exact Or.inl h
      · exact Or.inr ((side htP hzc hs hsc).2 h)
  · intro x _ hx
    have hxP : x ∉ P := fun h => hx (hPT h)
    obtain ⟨z, hzc, hxz, hz⟩ :=
      (hcomp x hxP).gapAbove x (self_mem_comp hxP) fun h => hx h.1
    refine ⟨z, trivial, hxz, fun s hs => ?_⟩
    by_cases hsc : s ∈ comp P x
    · exact hz s ⟨hs, hsc⟩
    rcases lt_or_gt_of_ne (show s ≠ x from fun he => hx (he ▸ hs)) with h | h
    · exact Or.inl h
    · exact Or.inr ((side hxP hzc hs hsc).1 h)
  · intro x _ hx
    have hxP : x ∉ P := fun h => hx (hPT h)
    obtain ⟨z, hzc, hzx, hz⟩ :=
      (hcomp x hxP).gapBelow x (self_mem_comp hxP) fun h => hx h.1
    refine ⟨z, trivial, hzx, fun s hs => ?_⟩
    by_cases hsc : s ∈ comp P x
    · exact hz s ⟨hs, hsc⟩
    rcases lt_or_gt_of_ne (show s ≠ x from fun he => hx (he ▸ hs)) with h | h
    · exact Or.inr ((side hxP hzc hs hsc).2 h)
    · exact Or.inl h
  · intro x _ hx
    have hxP : x ∉ P := fun h => hx (hPT h)
    have hxc := self_mem_comp hxP
    -- points of `T` below `x` outside the component lie below some point of `P` below `x`
    have lowP : ∀ s ∈ T, s < x → s ∉ comp P x → ∃ v ∈ P, s ≤ v ∧ v < x := by
      intro s _ hsx hsc
      obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
      · exact absurd (lt_of_le_of_lt (h1.trans h2) hsx) (lt_irrefl _)
      · exact ⟨v, hv, h1, lt_of_le_of_ne h2 fun he => hxP (he ▸ hv)⟩
    have highP : ∀ s ∈ T, x < s → s ∉ comp P x → ∃ v ∈ P, x < v ∧ v ≤ s := by
      intro s _ hsx hsc
      obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
      · exact ⟨v, hv, lt_of_le_of_ne h1 fun he => hxP (he.symm ▸ hv), h2⟩
      · exact absurd (lt_of_lt_of_le hsx (h1.trans h2)) (lt_irrefl _)
    rcases (hcomp x hxP).noLimit x hxc fun h => hx h.1 with
      ⟨t, ⟨htT, htc⟩, htx, hm⟩ | ⟨t, ⟨htT, htc⟩, htx, hm⟩ | h | h
    · refine Or.inl ⟨t, htT, htx, fun s hs hsx => ?_⟩
      by_cases hsc : s ∈ comp P x
      · exact hm s ⟨hs, hsc⟩ hsx
      · exact ((side hxP htc hs hsc).2 hsx).le
    · refine Or.inr (Or.inl ⟨t, htT, htx, fun s hs hsx => ?_⟩)
      by_cases hsc : s ∈ comp P x
      · exact hm s ⟨hs, hsc⟩ hsx
      · exact ((side hxP htc hs hsc).1 hsx).le
    · -- the component part of `T` lies above `x`; use the left shape of `P`
      by_cases hlc : LeftClosed P x
      · rcases hlc with ⟨p, hp, hpx, hpm⟩ | hall
        · refine Or.inl ⟨p, hPT hp, hpx, fun s hs hsx => ?_⟩
          by_cases hsc : s ∈ comp P x
          · exact absurd (h s ⟨hs, hsc⟩) (not_lt.mpr hsx.le)
          · obtain ⟨v, hv, hsv, hvx⟩ := lowP s hs hsx hsc
            exact hsv.trans (hpm v hv hvx)
        · refine Or.inr (Or.inr (Or.inl fun s hs => ?_))
          rcases lt_or_gt_of_ne (show s ≠ x from fun he => hx (he ▸ hs)) with hsx | hsx
          · by_cases hsc : s ∈ comp P x
            · exact h s ⟨hs, hsc⟩
            · obtain ⟨v, hv, -, hvx⟩ := lowP s hs hsx hsc
              exact absurd (hall v hv) (not_lt.mpr hvx.le)
          · exact hsx
      · exfalso
        refine hlc ((hbot x hxP).mp ⟨x, hxc, fun s hs => h s hs⟩)
    · by_cases hrc : RightClosed P x
      · rcases hrc with ⟨p, hp, hpx, hpm⟩ | hall
        · refine Or.inr (Or.inl ⟨p, hPT hp, hpx, fun s hs hsx => ?_⟩)
          by_cases hsc : s ∈ comp P x
          · exact absurd (h s ⟨hs, hsc⟩) (not_lt.mpr hsx.le)
          · obtain ⟨v, hv, hxv, hvs⟩ := highP s hs hsx hsc
            exact (hpm v hv hxv).trans hvs
        · refine Or.inr (Or.inr (Or.inr fun s hs => ?_))
          rcases lt_or_gt_of_ne (show s ≠ x from fun he => hx (he ▸ hs)) with hsx | hsx
          · exact hsx
          · by_cases hsc : s ∈ comp P x
            · exact h s ⟨hs, hsc⟩
            · obtain ⟨v, hv, hxv, -⟩ := highP s hs hsx hsc
              exact absurd (hall v hv) (not_lt.mpr hxv.le)
      · exfalso
        refine hrc ((htop x hxP).mp ⟨x, hxc, fun s hs => h s hs⟩)
  · obtain ⟨x, hxP, hx⟩ := hlow
    obtain ⟨z, hzc, hz⟩ := (hbot x hxP).mpr (Or.inr hx)
    refine ⟨z, trivial, fun s hs => ?_⟩
    by_cases hsc : s ∈ comp P x
    · exact hz s ⟨hs, hsc⟩
    obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
    · exact lt_of_lt_of_le ((hzc v hv).1 h1) h2
    · exact absurd (hx v hv) (not_lt.mpr h2)
  · obtain ⟨x, hxP, hx⟩ := hhigh
    obtain ⟨z, hzc, hz⟩ := (htop x hxP).mpr (Or.inr hx)
    refine ⟨z, trivial, fun s hs => ?_⟩
    by_cases hsc : s ∈ comp P x
    · exact hz s ⟨hs, hsc⟩
    obtain ⟨v, hv, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := exists_of_notMem_comp hsc
    · exact absurd (hx v hv) (not_lt.mpr h1)
    · exact lt_of_le_of_lt h1 ((hzc v hv).2 h2)

end R_101578

end DartLean
