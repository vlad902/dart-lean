module

public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section

/-! # Flag-adapted projections

Let `V` be a vector space with an exhaustive increasing filtration `U₀ ≤ U₁ ≤ ⋯` (a "flag") and let
`W ≤ V` be **any** subspace.  Then there is a projection `e` of `V` onto `W` that preserves every
`Uₙ` (`exists_proj_flag`).

Construction: complements `Kₙ` of `W ⊓ Uₙ` in `Uₙ` can be chosen increasing (`exists_extend`:
extend `Kₙ₋₁` by `C ⊓ Uₙ` for a complement `C` of `(W ⊓ Uₙ) ⊔ Kₙ₋₁`; disjointness from `W` is the
modular-lattice lemma `Disjoint.disjoint_sup_right_of_disjoint_sup_left`), and `C = ⋃ Kₙ` is a
complement of `W` with `Uₙ = (W ⊓ Uₙ) ⊕ (C ⊓ Uₙ)`; `e` is the projection along `C`.

This is the "IMG" lemma behind the semihereditary / CS arguments for `T_ω(ℚ)` (`R_176`): every
subspace of `V = ℚ^{(ω)}` (or `Vᵐ`) is the image of an idempotent upper triangular matrix. -/

namespace DartLean.FlagAdaptedProjection

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- One step: extend a subspace `K' ≤ U` disjoint from `W` to a complement of `W ⊓ U` in `U`. -/
theorem exists_extend (W U K' : Submodule K V) (hK'U : K' ≤ U) (hdisj : Disjoint W K') :
    ∃ K'' : Submodule K V, K' ≤ K'' ∧ K'' ≤ U ∧ Disjoint W K'' ∧ U ≤ W ⊔ K'' := by
  obtain ⟨C, hC⟩ := exists_isCompl ((W ⊓ U) ⊔ K')
  have haU : (W ⊓ U) ⊔ K' ≤ U := sup_le inf_le_right hK'U
  refine ⟨K' ⊔ (C ⊓ U), le_sup_left, sup_le hK'U inf_le_right, ?_, ?_⟩
  · have h1 : Disjoint (W ⊓ U) K' := hdisj.mono_left inf_le_left
    have h2 : Disjoint ((W ⊓ U) ⊔ K') (C ⊓ U) := hC.disjoint.mono_right inf_le_left
    have h3 := h1.disjoint_sup_right_of_disjoint_sup_left h2
    rw [disjoint_iff] at h3 ⊢
    have hle : K' ⊔ (C ⊓ U) ≤ U := sup_le hK'U inf_le_right
    calc W ⊓ (K' ⊔ (C ⊓ U)) = W ⊓ (U ⊓ (K' ⊔ (C ⊓ U))) := by rw [inf_eq_right.mpr hle]
      _ = (W ⊓ U) ⊓ (K' ⊔ (C ⊓ U)) := by rw [inf_assoc]
      _ = ⊥ := h3
  · have hmod : ((W ⊓ U) ⊔ K' ⊔ C) ⊓ U = (W ⊓ U) ⊔ K' ⊔ (C ⊓ U) :=
      sup_inf_assoc_of_le C haU
    calc U = ((W ⊓ U) ⊔ K' ⊔ C) ⊓ U := by rw [hC.sup_eq_top, top_inf_eq]
      _ = (W ⊓ U) ⊔ K' ⊔ (C ⊓ U) := hmod
      _ ≤ W ⊔ (K' ⊔ (C ⊓ U)) := by
        rw [sup_assoc]
        exact sup_le_sup_right inf_le_left _

/-- A complement of `W` compatible with an exhaustive increasing filtration. -/
theorem exists_isCompl_flag (W : Submodule K V) (U : ℕ → Submodule K V) (hmono : Monotone U)
    (hexh : ∀ v, ∃ n, v ∈ U n) :
    ∃ C : Submodule K V, IsCompl W C ∧ ∀ n, U n ≤ (W ⊓ U n) ⊔ (C ⊓ U n) := by
  let P : ℕ → Submodule K V → Prop := fun n K' => K' ≤ U n ∧ Disjoint W K' ∧ U n ≤ W ⊔ K'
  have step : ∀ n (K' : Submodule K V), K' ≤ U n → Disjoint W K' →
      ∃ K'' : Submodule K V, K' ≤ K'' ∧ P n K'' := fun n K' h1 h2 => by
    obtain ⟨K'', a, b, c, d⟩ := exists_extend W (U n) K' h1 h2
    exact ⟨K'', a, b, c, d⟩
  let seq : (n : ℕ) → {K' : Submodule K V // P n K'} := fun n =>
    Nat.rec (motive := fun n => {K' : Submodule K V // P n K'})
      ⟨Classical.choose (step 0 ⊥ bot_le disjoint_bot_right),
        (Classical.choose_spec (step 0 ⊥ bot_le disjoint_bot_right)).2⟩
      (fun n prev =>
        ⟨Classical.choose (step (n + 1) prev.val (prev.property.1.trans (hmono n.le_succ)) prev.property.2.1),
          (Classical.choose_spec
            (step (n + 1) prev.val (prev.property.1.trans (hmono n.le_succ)) prev.property.2.1)).2⟩) n
  have hseq_succ : ∀ n, (seq n).val ≤ (seq (n + 1)).val := fun n =>
    (Classical.choose_spec
      (step (n + 1) (seq n).val ((seq n).property.1.trans (hmono n.le_succ)) (seq n).property.2.1)).1
  have hseq_mono : Monotone fun n => (seq n).val := monotone_nat_of_le_succ hseq_succ
  refine ⟨⨆ n, (seq n).val, ⟨?_, ?_⟩, fun n => ?_⟩
  · rw [disjoint_iff, eq_bot_iff]
    rintro x ⟨hxW, hxC⟩
    obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hseq_mono.directed_le).mp hxC
    have := (seq n).property.2.1
    rw [disjoint_iff, eq_bot_iff] at this
    exact this ⟨hxW, hn⟩
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    obtain ⟨n, hn⟩ := hexh v
    exact sup_le_sup_left (le_iSup (fun n => (seq n).val) n) W ((seq n).property.2.2 hn)
  · have hle : (seq n).val ≤ U n := (seq n).property.1
    have hmod : ((seq n).val ⊔ W) ⊓ U n = (seq n).val ⊔ (W ⊓ U n) := sup_inf_assoc_of_le W hle
    calc U n = (W ⊔ (seq n).val) ⊓ U n := (inf_eq_right.mpr (seq n).property.2.2).symm
      _ = (seq n).val ⊔ (W ⊓ U n) := by rw [sup_comm]; exact hmod
      _ ≤ (W ⊓ U n) ⊔ ((⨆ n, (seq n).val) ⊓ U n) := by
        rw [sup_comm]
        exact sup_le_sup_left (le_inf (le_iSup (fun n => (seq n).val) n) hle) _

/-- **Flag-adapted projection onto an arbitrary subspace.** -/
theorem exists_proj_flag (W : Submodule K V) (U : ℕ → Submodule K V) (hmono : Monotone U)
    (hexh : ∀ v, ∃ n, v ∈ U n) :
    ∃ e : V →ₗ[K] V, (∀ v, e v ∈ W) ∧ (∀ w ∈ W, e w = w) ∧ ∀ n, ∀ u ∈ U n, e u ∈ U n := by
  obtain ⟨C, hC, hflag⟩ := exists_isCompl_flag W U hmono hexh
  set P := Submodule.projectionOnto W C hC
  refine ⟨W.subtype ∘ₗ P, fun v => (P v).property, fun w hw => ?_, fun n u hu => ?_⟩
  · have h := Submodule.projectionOnto_apply_left hC ⟨w, hw⟩
    change ((P w : W) : V) = w
    rw [show P w = ⟨w, hw⟩ from h]
  · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (hflag n hu)
    have ha0 : P a = ⟨a, ha.1⟩ := Submodule.projectionOnto_apply_left hC ⟨a, ha.1⟩
    have hb0 : P b = 0 := Submodule.projectionOnto_apply_right hC ⟨b, hb.1⟩
    change ((P (a + b) : W) : V) ∈ U n
    rw [map_add, ha0, hb0, add_zero]
    exact ha.2

end DartLean.FlagAdaptedProjection
