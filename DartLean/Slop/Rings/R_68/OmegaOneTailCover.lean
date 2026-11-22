module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.SetTheory.Ordinal.Topology

@[expose] public section

/-!
# Dowker's tail lemma for the space of countable ordinals

C. H. Dowker, *Local dimension of normal spaces*, Quart. J. Math. Oxford (2) **6** (1955),
101–120, §6, statement **[6.1]** on p. 114 (proof pp. 114–115):

> If `{U_j}` is a countable (or finite) covering of `T` [by open sets], then for some integer `j`
> and some `α ∈ T`, `T^α ⊆ U_j`,

where `T` is the set of ordinals `< ω₁` with the order topology and `T^α = {β ∈ T : β > α}`.

Dowker's proof, transcribed:

> Assume on the contrary that for each `α` and `j` there is some `β ∈ T` with `β > α` such that
> the interval `(α, β) = {ξ : α < ξ < β}` is not contained in `U_j`. Let the least such `β` be
> `β_j(α)`. Let `γ(α)` be the least upper bound of the sequence of ordinals `β_j(α)`. Then
> `α < γ(α) < ω₁` and `γ(α) ∈ T`. Let `α₁ = γ(0)`, `α₂ = γ(α₁)`, …, `α_{r+1} = γ(α_r)`, ….
> Then the sequence `{α_r}` has a least upper bound `δ` in `T` and `δ > α_r` since
> `α_{r+1} > α_r`. But `δ` is in some set `U_j` of the covering and is in some interval `(α, β)`
> contained in `U_j`. Then `α < δ`, and hence, for some `r`, `α < α_r` and
> `(α_r, β_j(α_r)) ⊆ (α, β) ⊆ U_j`, which is absurd.

(The Lean proof does not need `β_j(α)` to be *least*; any witness chosen by `choose` does.)

## Carrying `T`

`T` is carried as the *subset* `Set.Iio (ω₁ : Ordinal.{0})` of `Ordinal`, which already carries
the order topology (`Mathlib/SetTheory/Ordinal/Topology.lean`).  Since `Set.Iio ω₁` is an **open**
subset of `Ordinal`, a subset of it is open for the subspace topology iff it is open in `Ordinal`
so no subtype juggling is needed.  The main statement
`DartLean.R_68.exists_tail_subset_of_isOpen_cover` speaks about open subsets of `Ordinal`
covering `Set.Iio ω₁`; `DartLean.R_68.exists_tail_subset_of_isOpen_cover'` is the subtype
version.

## Main results

* `DartLean.R_68.exists_Ioc_subset_of_isSuccLimit` — the only topological input: an open set
  containing a limit ordinal `δ` contains a half-open interval `(α, δ]`.
* `DartLean.R_68.exists_tail_subset_of_isOpen_cover` — Dowker [6.1].
-/

namespace DartLean
namespace R_68

open Order Set
open scoped Ordinal

/-- The space `T` of countable ordinals, as a subset of `Ordinal` (it carries the subspace
topology, which agrees with its order topology since `T` is an order-connected *open* subset). -/
noncomputable def T : Set Ordinal.{0} := Set.Iio ω₁

theorem mem_T_iff {α : Ordinal} : α ∈ T ↔ α < ω₁ := Iff.rfl

theorem isOpen_T : IsOpen T := isOpen_Iio

/-- The tail `T^α = {β : α < β < ω₁}`. -/
noncomputable def tail (α : Ordinal.{0}) : Set Ordinal.{0} := Set.Ioo α ω₁

theorem mem_tail_iff {α β : Ordinal} : β ∈ tail α ↔ α < β ∧ β < ω₁ := Iff.rfl

theorem tail_subset_T (α : Ordinal) : tail α ⊆ T := fun _ hx => hx.2

theorem isOpen_tail (α : Ordinal) : IsOpen (tail α) := isOpen_Ioo

theorem tail_subset_tail {α β : Ordinal} (h : β ≤ α) : tail α ⊆ tail β :=
  fun _ hx => ⟨h.trans_lt hx.1, hx.2⟩

theorem tail_nonempty {α : Ordinal} (h : α < ω₁) : (tail α).Nonempty :=
  ⟨Order.succ α, Order.lt_succ α, (Cardinal.isSuccLimit_omega 1).succ_lt h⟩

/-- The only topological input to Dowker [6.1]: if `U` is open and `δ ∈ U` is a limit ordinal,
then `U` contains a half-open interval `(α, δ]` with `α < δ`. -/
theorem exists_Ioc_subset_of_isSuccLimit {U : Set Ordinal.{0}} (hU : IsOpen U) {δ : Ordinal}
    (hδ : δ ∈ U) (hlim : IsSuccLimit δ) : ∃ α < δ, Set.Ioc α δ ⊆ U := by
  obtain ⟨α, hα, hsub⟩ := SuccOrder.isOpen_iff.1 hU δ hδ hlim
  refine ⟨α, hα, fun x hx => ?_⟩
  rcases eq_or_lt_of_le hx.2 with rfl | h
  · exact hδ
  · exact hsub ⟨hx.1, h⟩

/-- **Dowker [6.1]**, *Local dimension of normal spaces*, p. 114: a countable open cover of the
space `T` of countable ordinals has a member containing a tail `T^α`. -/
theorem exists_tail_subset_of_isOpen_cover {ι : Type*} [Countable ι] {U : ι → Set Ordinal.{0}}
    (hU : ∀ j, IsOpen (U j)) (hcov : T ⊆ ⋃ j, U j) :
    ∃ (j : ι) (α : Ordinal), α < ω₁ ∧ tail α ⊆ U j := by
  have : Small.{0} ι := Countable.toSmall.{0} ι
  have hω₁ : IsSuccLimit (ω₁ : Ordinal) := Cardinal.isSuccLimit_omega 1
  by_contra hcon
  push Not at hcon
  -- For every `α < ω₁` and every `j` there is `b` with `α < b < ω₁` and `(α, b) ⊄ U j`.
  have key : ∀ α : Ordinal, ∀ j : ι, ∃ b : Ordinal,
      α < ω₁ → b < ω₁ ∧ α < b ∧ ¬ Set.Ioo α b ⊆ U j := by
    intro α j
    by_cases hα : α < ω₁
    · obtain ⟨x, hx, hxU⟩ := Set.not_subset.1 (hcon j α hα)
      exact ⟨succ x, fun _ => ⟨hω₁.succ_lt hx.2, hx.1.trans (lt_succ x),
        fun h => hxU (h ⟨hx.1, lt_succ x⟩)⟩⟩
    · exact ⟨0, fun h => absurd h hα⟩
  choose b hb using key
  -- `γ α` dominates every `b α j` and is `> α`, and stays below `ω₁`.
  obtain ⟨γ, hγ_lt, hγ_gt, hb_le⟩ : ∃ γ : Ordinal → Ordinal,
      (∀ α, α < ω₁ → γ α < ω₁) ∧ (∀ α, α < γ α) ∧ (∀ α j, b α j ≤ γ α) := by
    refine ⟨fun α => (⨆ j, b α j) ⊔ succ α, fun α hα => ?_, fun α => ?_, fun α j => ?_⟩
    · exact max_lt (Ordinal.iSup_lt_omega_one fun j => (hb α j hα).1) (hω₁.succ_lt hα)
    · exact (lt_succ α).trans_le le_sup_right
    · exact le_sup_of_le_left (Ordinal.le_iSup (fun j => b α j) j)
  -- The strictly increasing sequence `α₀ = 0`, `α_{r+1} = γ αᵣ`.
  obtain ⟨A, hA0, hAsucc⟩ : ∃ A : ℕ → Ordinal, A 0 = 0 ∧ ∀ n, A (n + 1) = γ (A n) :=
    ⟨fun n => Nat.rec (0 : Ordinal) (fun _ a => γ a) n, rfl, fun _ => rfl⟩
  have hA_lt : ∀ n, A n < ω₁ := by
    intro n
    induction n with
    | zero => exact hA0 ▸ (Ordinal.omega0_pos.trans Ordinal.omega0_lt_omega_one)
    | succ n ih => exact (hAsucc n) ▸ hγ_lt _ ih
  have hA_mono : ∀ n, A n < A (n + 1) := fun n => (hAsucc n) ▸ hγ_gt (A n)
  have hA_le : ∀ n, A n ≤ ⨆ m, A m := fun n => Ordinal.le_iSup A n
  have hδ_lt : (⨆ n, A n) < ω₁ := Ordinal.iSup_lt_omega_one hA_lt
  have hδ_lim : IsSuccLimit (⨆ n, A n) := by
    refine ⟨not_isMin_iff.2 ⟨A 0, (hA_mono 0).trans_le (hA_le 1)⟩, ?_⟩
    rw [isSuccPrelimit_iff_succ_lt]
    intro c hc
    obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 hc
    exact ((succ_le_of_lt hn).trans_lt (hA_mono n)).trans_le (hA_le (n + 1))
  -- `δ` lies in some `U j`, hence in an interval `(a, δ] ⊆ U j`.
  obtain ⟨_, ⟨j, rfl⟩, hjδ⟩ := hcov hδ_lt
  obtain ⟨a, ha, hasub⟩ := exists_Ioc_subset_of_isSuccLimit (hU j) hjδ hδ_lim
  obtain ⟨r, hr⟩ := Ordinal.lt_iSup_iff.1 ha
  refine (hb (A r) j (hA_lt r)).2.2 fun x hx => hasub ⟨hr.trans hx.1, ?_⟩
  exact hx.2.le.trans ((hb_le (A r) j).trans ((hAsucc r).ge.trans (hA_le (r + 1))))

/-- Subtype form of Dowker [6.1]: a countable open cover of the space `↥T` of countable ordinals
has a member containing a tail. -/
theorem exists_tail_subset_of_isOpen_cover' {ι : Type*} [Countable ι]
    {U : ι → Set (T : Set Ordinal.{0})} (hU : ∀ j, IsOpen (U j)) (hcov : ⋃ j, U j = Set.univ) :
    ∃ (j : ι) (α : Ordinal), α < ω₁ ∧ ∀ β : (T : Set Ordinal.{0}), α < (β : Ordinal) → β ∈ U j := by
  have hopen : ∀ j, IsOpen ((↑) '' U j : Set Ordinal.{0}) := fun j =>
    (isOpen_T.isOpenEmbedding_subtypeVal).isOpenMap _ (hU j)
  have hcov' : T ⊆ ⋃ j, ((↑) '' U j : Set Ordinal.{0}) := by
    intro x hx
    have : (⟨x, hx⟩ : (T : Set Ordinal.{0})) ∈ ⋃ j, U j := by rw [hcov]; trivial
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := this
    exact Set.mem_iUnion.2 ⟨j, ⟨⟨x, hx⟩, hj, rfl⟩⟩
  obtain ⟨j, α, hα, hsub⟩ := exists_tail_subset_of_isOpen_cover hopen hcov'
  refine ⟨j, α, hα, fun β hβ => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hsub ⟨hβ, β.property⟩
  exact Subtype.val_injective hxy ▸ hy

end R_68
end DartLean
