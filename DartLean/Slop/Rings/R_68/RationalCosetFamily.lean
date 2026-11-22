module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.SetTheory.Cardinal.Aleph

@[expose] public section

/-!
# An `ℵ₁`-indexed family of dense, pairwise disjoint, rational-free congruence classes in `[0,1]`

This is the second ingredient of Dowker's example of a zero-dimensional space whose Stone–Čech
compactification is not zero-dimensional (C. H. Dowker, *Local dimension of normal spaces*,
Quart. J. Math. Oxford (2) **6** (1955), 101–120, §6, pp. 114–117).  Dowker only says

> Let `Q_α`, for `α ∈ T`, be `ℵ₁` distinct congruence classes of `I` mod the rationals

(p. 115), which is possible because there are `𝔠 ≥ ℵ₁` such classes.  Here we make this explicit
and add the two extra properties his argument silently uses: the classes are *dense* in `[0,1]`
(automatic: a class is a coset `r + ℚ`), and none of them is the class of the rationals
(so every rational of `[0,1]` lies outside all the `Q_α`).

## Construction

`ℝ` is partitioned into the congruence classes mod `ℚ` (`DartLean.R_68.ratSetoid`).  Each
class is countable, so if there were only countably many classes then `ℝ` would be countable;
hence there are more than `ℵ₀` classes, i.e. `ℵ₁ ≤ #(ℝ / ℚ)`.  Dropping the class of `0` leaves a
set of classes of the same cardinality, and `ℵ₁ = #(Set.Iio (ω₁ : Ordinal))` gives an injection
`α ↦ Q α` from the countable ordinals into the irrational classes.  Representatives are
normalized into `[0, 1)` by `Int.fract`, which does not change the class.

## Main definitions and results

* `DartLean.R_68.r : Ordinal → ℝ` — the representative of the `α`-th class, in `[0,1)`;
* `DartLean.R_68.Q : Ordinal → Set ℝ` — `Q α = (r α + ℚ) ∩ [0,1]`;
* `Q_subset_Icc`, `mem_Q_iff`, `r_mem_Q`;
* `irrational_r`, `rat_notMem_Q` — no `Q α` contains a rational;
* `Q_disjoint`, `pairwiseDisjoint_Q` — the `Q α`, `α < ω₁`, are pairwise disjoint;
* `exists_mem_Q_mem_Ioo`, `closure_Q` — each `Q α` is dense in `[0,1]`;
* `subsingleton_setOf_mem_Q` — a real lies in at most one `Q σ` with `σ < ω₁`.
-/

namespace DartLean
namespace R_68

open Cardinal Set
open scoped Ordinal

/-- Congruence mod the rationals: `x ≈ y` iff `x - y ∈ ℚ`. -/
def ratSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := by
    refine ⟨fun x => ⟨0, by simp⟩, ?_, ?_⟩
    · rintro x y ⟨q, hq⟩
      exact ⟨-q, by push_cast; linarith⟩
    · rintro x y z ⟨q, hq⟩ ⟨q', hq'⟩
      exact ⟨q + q', by push_cast; linarith⟩

/-- The set of congruence classes of `ℝ` mod `ℚ`. -/
abbrev RatClass : Type := Quotient ratSetoid

theorem ratClass_eq_iff {x y : ℝ} :
    (Quotient.mk ratSetoid x = Quotient.mk ratSetoid y) ↔ ∃ q : ℚ, x - y = q :=
  Quotient.eq (r := ratSetoid)

/-- Each congruence class mod `ℚ` is countable. -/
theorem countable_ratClass_fiber (c : RatClass) :
    (Quotient.mk ratSetoid ⁻¹' {c}).Countable := by
  refine Set.Countable.mono ?_ (Set.countable_range fun q : ℚ => c.out + q)
  intro y hy
  have hy' : Quotient.mk ratSetoid y = Quotient.mk ratSetoid c.out := by
    simpa [Quotient.out_eq] using hy
  obtain ⟨q, hq⟩ := ratClass_eq_iff.1 hy'
  exact ⟨q, by linarith⟩

/-- There are uncountably many congruence classes mod `ℚ`: otherwise `ℝ` would be a countable
union of countable sets. -/
theorem not_countable_ratClass : ¬ Countable RatClass := by
  intro h
  refine Cardinal.not_countable_real ?_
  have huniv : (Set.univ : Set ℝ) = ⋃ c : RatClass, (Quotient.mk ratSetoid ⁻¹' {c}) := by
    ext x; simp
  rw [huniv]
  exact Set.countable_iUnion fun c => countable_ratClass_fiber c

theorem aleph_one_le_mk_ratClass : ℵ₁ ≤ #RatClass := by
  rw [Cardinal.aleph_one_le_iff, ← not_le, Cardinal.mk_le_aleph0_iff]
  exact not_countable_ratClass

/-- The congruence classes other than the class of the rationals. -/
def irrClass : Set RatClass := ({Quotient.mk ratSetoid 0} : Set RatClass)ᶜ

theorem mem_irrClass_iff {c : RatClass} : c ∈ irrClass ↔ c ≠ Quotient.mk ratSetoid 0 := Iff.rfl

theorem aleph_one_le_mk_irrClass : ℵ₁ ≤ #(irrClass : Set RatClass) := by
  have hsum : 1 + #(irrClass : Set RatClass) = #RatClass := by
    rw [irrClass, ← Cardinal.mk_sum_compl ({Quotient.mk ratSetoid 0} : Set RatClass),
      Cardinal.mk_singleton]
  have hinf : ℵ₀ ≤ #(irrClass : Set RatClass) := by
    by_contra h
    rw [not_le] at h
    have hlt : 1 + #(irrClass : Set RatClass) < ℵ₀ :=
      Cardinal.add_lt_aleph0 Cardinal.one_lt_aleph0 h
    rw [hsum] at hlt
    exact absurd (aleph_one_le_mk_ratClass.trans_lt hlt)
      (not_lt.2 Cardinal.aleph0_lt_aleph_one.le)
  calc ℵ₁ ≤ #RatClass := aleph_one_le_mk_ratClass
    _ = 1 + #(irrClass : Set RatClass) := hsum.symm
    _ = #(irrClass : Set RatClass) + 1 := add_comm _ _
    _ = #(irrClass : Set RatClass) := Cardinal.add_one_eq hinf

/-- There are at least `ℵ₁` congruence classes mod `ℚ` other than the class of the rationals,
so the countable ordinals inject into them. -/
theorem nonempty_classEmbedding :
    Nonempty ((Set.Iio (ω₁ : Ordinal.{0})) ↪ (irrClass : Set RatClass)) := by
  rw [← Cardinal.lift_mk_le']
  have h1 : #(Set.Iio (ω₁ : Ordinal.{0})) = Cardinal.lift.{1} (ℵ₁ : Cardinal.{0}) := by
    rw [Ordinal.cardinalMk_Iio, Ordinal.card_omega]
  rw [h1]
  simpa using (Cardinal.lift_le.{1}).2 aleph_one_le_mk_irrClass

/-- A chosen injection from the countable ordinals into the non-rational congruence classes. -/
noncomputable def classEmbedding :
    (Set.Iio (ω₁ : Ordinal.{0})) ↪ (irrClass : Set RatClass) :=
  Classical.choice nonempty_classEmbedding

/-- The representative in `[0, 1)` of the `α`-th congruence class (junk value `0` for
`α ≥ ω₁`). -/
noncomputable def r (α : Ordinal.{0}) : ℝ :=
  if h : α < ω₁ then Int.fract (classEmbedding ⟨α, h⟩ : RatClass).out else 0

theorem r_def {α : Ordinal.{0}} (h : α < ω₁) :
    r α = Int.fract (classEmbedding ⟨α, h⟩ : RatClass).out := by
  simp [r, h]

theorem r_mem_Ico (α : Ordinal.{0}) (h : α < ω₁) : r α ∈ Set.Ico (0 : ℝ) 1 := by
  rw [r_def h]
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem mk_r (α : Ordinal.{0}) (h : α < ω₁) :
    Quotient.mk ratSetoid (r α) = (classEmbedding ⟨α, h⟩ : RatClass) := by
  rw [r_def h]
  set x : ℝ := (classEmbedding ⟨α, h⟩ : RatClass).out with hx
  have : Quotient.mk ratSetoid (Int.fract x) = Quotient.mk ratSetoid x := by
    refine ratClass_eq_iff.2 ⟨-(⌊x⌋ : ℚ), ?_⟩
    rw [Int.fract]
    push_cast
    ring
  rw [this, hx, Quotient.out_eq]

/-- Every representative is irrational. -/
theorem irrational_r (α : Ordinal.{0}) (h : α < ω₁) (q : ℚ) : r α ≠ (q : ℝ) := by
  intro hq
  have hmem := (classEmbedding ⟨α, h⟩).property
  rw [mem_irrClass_iff] at hmem
  exact hmem (by rw [← mk_r α h, hq]; exact ratClass_eq_iff.2 ⟨q, by simp⟩)

/-- Distinct countable ordinals give representatives that are incongruent mod `ℚ`. -/
theorem r_sub_r_irrational {α β : Ordinal.{0}} (hα : α < ω₁) (hβ : β < ω₁) (hne : α ≠ β)
    (q : ℚ) : r α - r β ≠ (q : ℝ) := by
  intro hq
  have : (classEmbedding ⟨α, hα⟩ : RatClass) = (classEmbedding ⟨β, hβ⟩ : RatClass) := by
    rw [← mk_r α hα, ← mk_r β hβ]
    exact ratClass_eq_iff.2 ⟨q, hq⟩
  exact hne (congrArg Subtype.val (classEmbedding.injective (Subtype.ext this)))

/-- `Q α` is the congruence class of `r α` mod `ℚ`, intersected with `[0,1]`. -/
def Q (α : Ordinal.{0}) : Set ℝ := {x | x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, x = r α + q}

theorem mem_Q_iff {α : Ordinal.{0}} {x : ℝ} :
    x ∈ Q α ↔ x ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ q : ℚ, x = r α + q := Iff.rfl

theorem Q_subset_Icc (α : Ordinal.{0}) : Q α ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx => hx.1

theorem r_mem_Q (α : Ordinal.{0}) (h : α < ω₁) : r α ∈ Q α :=
  ⟨⟨(r_mem_Ico α h).1, (r_mem_Ico α h).2.le⟩, 0, by simp⟩

/-- No `Q α` contains a rational number. -/
theorem rat_notMem_Q (α : Ordinal.{0}) (h : α < ω₁) (q : ℚ) : (q : ℝ) ∉ Q α := by
  rintro ⟨-, q', hq'⟩
  exact irrational_r α h (q - q') (by push_cast; linarith)

/-- The classes `Q α`, `α < ω₁`, are pairwise disjoint. -/
theorem Q_disjoint {α β : Ordinal.{0}} (hα : α < ω₁) (hβ : β < ω₁) (hne : α ≠ β) :
    Disjoint (Q α) (Q β) := by
  rw [Set.disjoint_left]
  rintro x ⟨-, q, hq⟩ ⟨-, q', hq'⟩
  exact r_sub_r_irrational hα hβ hne (q' - q) (by push_cast; linarith)

theorem pairwiseDisjoint_Q :
    (Set.Iio (ω₁ : Ordinal.{0})).PairwiseDisjoint Q :=
  fun _ hα _ hβ hne => Q_disjoint hα hβ hne

/-- A real number lies in at most one of the classes `Q σ`, `σ < ω₁`. -/
theorem subsingleton_setOf_mem_Q (x : ℝ) : {σ : Ordinal.{0} | σ < ω₁ ∧ x ∈ Q σ}.Subsingleton := by
  rintro σ ⟨hσ, hxσ⟩ τ ⟨hτ, hxτ⟩
  by_contra hne
  exact Set.disjoint_left.1 (Q_disjoint hσ hτ hne) hxσ hxτ

/-- Each `Q α` meets every nonempty open subinterval of `[0,1]`. -/
theorem exists_mem_Q_mem_Ioo (α : Ordinal.{0}) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ x ∈ Q α, x ∈ Set.Ioo a b := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - r α < b - r α by linarith)
  refine ⟨r α + q, ⟨⟨by linarith, by linarith⟩, q, rfl⟩, by linarith, by linarith⟩

/-- Each `Q α` is dense in `[0,1]`. -/
theorem closure_Q (α : Ordinal.{0}) : closure (Q α) = Set.Icc (0 : ℝ) 1 := by
  refine Subset.antisymm (closure_minimal (Q_subset_Icc α) isClosed_Icc) ?_
  intro x hx
  obtain ⟨hx0, hx1⟩ := hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  set a : ℝ := max 0 (x - ε / 2) with hadef
  set b : ℝ := min 1 (x + ε / 2) with hbdef
  have hab : a < b := by
    refine max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨y, hyQ, hy⟩ := exists_mem_Q_mem_Ioo α (le_max_left _ _) hab (min_le_left _ _)
  refine ⟨y, hball ?_, hyQ⟩
  have h1 : x - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
  have h2 : y < x + ε / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

end R_68
end DartLean
