module

public import Mathlib.Data.Set.Countable
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Algebra.Group.Subsemigroup.Defs

@[expose] public section

/-! # Countable closure under countably many `∀∃` demands

A *demand system* on a type `α` is a map `W : Finset α → Set α` with every `W E` countable: `W E`
is the set of witnesses that the finitely many parameters `E` require (for a `∀∃` demand, one
chosen witness per instance with parameters in `E`; closure under a binary operation is the
demand `W E ⊇ {a * b : a, b ∈ E}`). Several sorts are handled by taking `α` a sum type.

* `CountableClosure.closure s W` — the ω-iteration `s = s₀ ⊆ s₁ ⊆ ⋯`,
  `s_{k+1} = s_k ∪ ⋃_{E ⊆ s_k finite} W E`, and its union.
* `CountableClosure.countable_closure`, `subset_closure`, `witness_subset_closure`,
  `closure_subset`: it is countable (for countable `s`), contains `s`, is closed under all demands,
  and is the least such set.
* `CountableClosure.exists_subsemigroup`: in a semigroup, a countable subsemigroup containing `s`
  and closed under the demands.
-/

namespace DartLean

namespace CountableClosure

variable {α : Type*}

/-- The `k`-th stage of the closure of `s` under the demand system `W`. -/
def stage (s : Set α) (W : Finset α → Set α) : ℕ → Set α
  | 0 => s
  | k + 1 => stage s W k ∪ ⋃ (E : Finset α) (_ : (E : Set α) ⊆ stage s W k), W E

/-- The closure of `s` under the demand system `W`: the union of the stages. -/
def closure (s : Set α) (W : Finset α → Set α) : Set α :=
  ⋃ k, stage s W k

variable {s : Set α} {W : Finset α → Set α}

theorem stage_succ_subset (k : ℕ) : stage s W k ⊆ stage s W (k + 1) :=
  Set.subset_union_left

theorem stage_mono {k l : ℕ} (h : k ≤ l) : stage s W k ⊆ stage s W l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (stage_succ_subset _)

theorem subset_closure : s ⊆ closure s W :=
  Set.subset_iUnion (stage s W) 0

theorem stage_subset_closure (k : ℕ) : stage s W k ⊆ closure s W :=
  Set.subset_iUnion (stage s W) k

/-- A finite subset of the closure lies in one stage. -/
theorem exists_stage_of_finset_subset (E : Finset α) (hE : (E : Set α) ⊆ closure s W) :
    ∃ k, (E : Set α) ⊆ stage s W k := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a E _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hE
    obtain ⟨k, hk⟩ := ih hE.2
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hE.1
    refine ⟨max k l, ?_⟩
    rw [Finset.coe_insert, Set.insert_subset_iff]
    exact ⟨stage_mono (le_max_right k l) hl, hk.trans (stage_mono (le_max_left k l))⟩

/-- The closure is closed under the demands. -/
theorem witness_subset_closure (E : Finset α) (hE : (E : Set α) ⊆ closure s W) :
    W E ⊆ closure s W := by
  obtain ⟨k, hk⟩ := exists_stage_of_finset_subset E hE
  refine Set.Subset.trans ?_ (stage_subset_closure (k + 1))
  intro x hx
  exact Set.mem_union_right _ (Set.mem_iUnion₂.mpr ⟨E, hk, hx⟩)

theorem countable_stage (hs : s.Countable) (hW : ∀ E, (W E).Countable) (k : ℕ) :
    (stage s W k).Countable := by
  classical
  induction k with
  | zero => exact hs
  | succ k ih =>
    refine ih.union ?_
    have : (⋃ (E : Finset α) (_ : (E : Set α) ⊆ stage s W k), W E) =
        ⋃ E : Finset (stage s W k), W (E.map (Function.Embedding.subtype _)) := by
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨E, hE, hx⟩
        refine ⟨E.subtype (· ∈ stage s W k), ?_⟩
        have : (E.subtype (· ∈ stage s W k)).map (Function.Embedding.subtype _) = E := by
          ext y
          simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype]
          exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hy => ⟨⟨y, hE hy⟩, hy, rfl⟩⟩
        rwa [this]
      · rintro ⟨E, hx⟩
        refine ⟨_, ?_, hx⟩
        intro y hy
        simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image] at hy
        obtain ⟨y, -, rfl⟩ := hy
        exact y.property
    rw [this]
    have : Countable (stage s W k) := ih.to_subtype
    exact Set.countable_iUnion fun E => hW _

/-- The closure lies in every set containing `s` that is closed under the demands. -/
theorem closure_subset {Q : Set α} (hs : s ⊆ Q) (hQ : ∀ E : Finset α, (E : Set α) ⊆ Q → W E ⊆ Q) :
    closure s W ⊆ Q := by
  refine Set.iUnion_subset fun k => ?_
  induction k with
  | zero => exact hs
  | succ k ih =>
    refine Set.union_subset ih (Set.iUnion₂_subset fun E hE => hQ E (hE.trans ih))

/-- The closure of a countable set under a countable-valued demand system is countable. -/
theorem countable_closure (hs : s.Countable) (hW : ∀ E, (W E).Countable) :
    (closure s W).Countable :=
  Set.countable_iUnion fun k => countable_stage hs hW k

/-- **Countable closure.** In a semigroup, a countable seed `s` and a countable-valued demand
system `W` give a countable subsemigroup containing `s` and closed under every demand. -/
theorem exists_subsemigroup [Semigroup α] (hs : s.Countable) (hW : ∀ E, (W E).Countable) :
    ∃ S : Subsemigroup α, (S : Set α).Countable ∧ s ⊆ S ∧
      ∀ E : Finset α, (E : Set α) ⊆ S → W E ⊆ S := by
  classical
  let W' : Finset α → Set α := fun E => W E ∪ (fun p : α × α => p.1 * p.2) '' ((E : Set α) ×ˢ (E : Set α))
  have hW' : ∀ E, (W' E).Countable := fun E =>
    (hW E).union ((Set.Finite.prod (Finset.finite_toSet E) (Finset.finite_toSet E)).countable.image _)
  refine ⟨⟨closure s W', fun {a b} ha hb => ?_⟩, countable_closure hs hW', subset_closure,
    fun E hE => Set.subset_union_left.trans (witness_subset_closure (W := W') E hE)⟩
  have hab : (({a, b} : Finset α) : Set α) ⊆ closure s W' := by
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl <;> assumption
  refine witness_subset_closure (W := W') _ hab (Set.mem_union_right _ ⟨(a, b), ?_, rfl⟩)
  simp [Set.mem_prod]

end CountableClosure

end DartLean
