module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.LinearAlgebra.Dimension.ErdosKaplansky
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-! # Linear compactness of the sequence space `F^ℕ`

Two facts about `ℕ → F` (`F` a field) with its product topology (`F` discrete), stated without
topology: a subspace is *open* when it contains every vector vanishing below some `N`, and
*closed* when it contains every vector that agrees, below every `n`, with one of its elements.

* `exists_mem_iInf_of_open`: a decreasing sequence of open subspaces, each containing a vector
  with `0`-th coordinate `1`, has such a vector in common (linear compactness of `F^ℕ`, in the
  "nested cosets of closed subspaces" form; the cosets here are `{v ∈ L m | v 0 = 1}`).
* `exists_van_le_of_closed`: a closed subspace whose quotient has countable dimension is open
  (otherwise `F^ℕ` itself embeds in the quotient, and `dim F^ℕ = #F^ℵ₀ > ℵ₀` by Erdős–Kaplansky).

These are the two halves of the open mapping theorem for continuous bijections of O'Meara's
space `F^ℕ × F^(ℕ)` (`R_80`'s units).
-/

namespace DartLean

namespace SeqLC

universe u

variable {F : Type u} [Field F]

/-- Restriction of a sequence to its first `n` coordinates. -/
def proj (F : Type u) [Field F] (n : ℕ) : (ℕ → F) →ₗ[F] (Fin n → F) :=
  LinearMap.pi fun i : Fin n => LinearMap.proj (R := F) (φ := fun _ : ℕ => F) i.val

theorem proj_apply (n : ℕ) (v : ℕ → F) (i : Fin n) : proj F n v i = v i := rfl

/-- **Linear compactness of `F^ℕ`** (nested form).  If `L m` is a decreasing sequence of open
subspaces of `F^ℕ` (each contains all vectors vanishing below some `N`) and each `L m` has a
vector with `0`-th coordinate `1`, then some vector with `0`-th coordinate `1` lies in every
`L m`. -/
theorem exists_mem_iInf_of_open (L : ℕ → Submodule F (ℕ → F)) (hL : Antitone L)
    (hopen : ∀ m, ∃ N, ∀ v : ℕ → F, (∀ j < N, v j = 0) → v ∈ L m)
    (h : ∀ m, ∃ v ∈ L m, v 0 = 1) : ∃ v : ℕ → F, (∀ m, v ∈ L m) ∧ v 0 = 1 := by
  classical
  -- for each level `n`, the projections of `L m` to `Fⁿ` stabilize
  have hstab : ∀ n, ∃ M, ∀ m, M ≤ m → (L m).map (proj F n) = (L M).map (proj F n) := by
    intro n
    let f : ℕ →o (Submodule F (Fin n → F))ᵒᵈ :=
      ⟨fun m => OrderDual.toDual ((L m).map (proj F n)), fun a b hab =>
        Submodule.map_mono (hL hab)⟩
    obtain ⟨M, hM⟩ := IsArtinian.monotone_stabilizes f
    exact ⟨M, fun m hm => (congrArg OrderDual.ofDual (hM m hm)).symm⟩
  choose M hM using hstab
  let M' : ℕ → ℕ := fun n => n + ∑ k ∈ Finset.range (n + 2), M k
  have hM'ge : ∀ n k, k < n + 2 → M k ≤ M' n := fun n k hk =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)).trans
      (Nat.le_add_left _ _)
  have hM'n : ∀ n, n ≤ M' n := fun n => Nat.le_add_right _ _
  have step : ∀ n (v : ℕ → F), v ∈ L (M' n) → v 0 = 1 →
      ∃ w ∈ L (M' (n + 1)), w 0 = 1 ∧ ∀ j < n + 1, w j = v j := by
    intro n v hv hv0
    have h1 : proj F (n + 1) v ∈ (L (M' (n + 1))).map (proj F (n + 1)) := by
      rw [hM (n + 1) _ (hM'ge (n + 1) (n + 1) (by omega)),
        ← hM (n + 1) _ (hM'ge n (n + 1) (by omega))]
      exact Submodule.mem_map_of_mem hv
    obtain ⟨w, hw, hwv⟩ := h1
    have hj : ∀ j < n + 1, w j = v j := fun j hj => congrFun hwv ⟨j, hj⟩
    exact ⟨w, hw, (hj 0 (Nat.succ_pos _)).trans hv0, hj⟩
  choose! nxt hnxt using step
  obtain ⟨v0, hv0, hv00⟩ := h (M' 0)
  let seq : ℕ → ℕ → F := fun n => Nat.rec v0 (fun k v => nxt k v) n
  have hseq_succ : ∀ n, seq (n + 1) = nxt n (seq n) := fun _ => rfl
  have hseq : ∀ n, seq n ∈ L (M' n) ∧ seq n 0 = 1 := by
    intro n
    induction n with
    | zero => exact ⟨hv0, hv00⟩
    | succ k ih =>
      rw [hseq_succ]
      exact ⟨(hnxt k _ ih.1 ih.2).1, (hnxt k _ ih.1 ih.2).2.1⟩
  have hagree : ∀ n m, n ≤ m → ∀ j ≤ n, seq m j = seq n j := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ m hnm ih =>
      intro j hj
      rw [hseq_succ, (hnxt m _ (hseq m).1 (hseq m).2).2.2 j (by omega), ih j hj]
  refine ⟨fun j => seq j j, fun m => ?_, (hseq 0).2⟩
  obtain ⟨N, hN⟩ := hopen m
  set n := max N m with hn
  have hdiff : (fun j => seq j j) - seq n ∈ L m := by
    refine hN _ fun j hj => ?_
    have : seq n j = seq j j := hagree j n (by omega) j le_rfl
    simp [this]
  have hsn : seq n ∈ L m := hL (show m ≤ M' n from le_trans (le_max_right _ _) (hM'n n))
    (hseq n).1
  simpa using add_mem hdiff hsn

/-- `dim_F F^ℕ > ℵ₀` (Erdős–Kaplansky: `dim_F F^ℕ = #F^ℵ₀ ≥ 2^ℵ₀`). -/
theorem aleph0_lt_rank_fun : Cardinal.aleph0 < Module.rank F (ℕ → F) := by
  rw [rank_fun_infinite, Cardinal.mk_pi, Cardinal.prod_const, Cardinal.lift_uzero,
    Cardinal.mk_nat, Cardinal.lift_aleph0]
  calc Cardinal.aleph0 < 2 ^ Cardinal.aleph0 := Cardinal.cantor _
    _ ≤ Cardinal.mk F ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩)

/-- `v` agrees with an element of `E` on its first `N` coordinates. -/
def Approx (E : Submodule F (ℕ → F)) (N : ℕ) (v : ℕ → F) : Prop :=
  ∃ e ∈ E, ∀ j < N, v j = e j

theorem Approx.mono {E : Submodule F (ℕ → F)} {N N' : ℕ} {v : ℕ → F} (h : Approx E N' v)
    (hN : N ≤ N') : Approx E N v := by
  obtain ⟨e, he, hv⟩ := h
  exact ⟨e, he, fun j hj => hv j (by omega)⟩

/-- **A closed subspace of `F^ℕ` of countable codimension is open.** -/
theorem exists_van_le_of_closed (E : Submodule F (ℕ → F))
    (hclosed : ∀ v : ℕ → F, (∀ n, Approx E n v) → v ∈ E)
    (hcount : Module.rank F ((ℕ → F) ⧸ E) ≤ Cardinal.aleph0) :
    ∃ N, ∀ v : ℕ → F, (∀ j < N, v j = 0) → v ∈ E := by
  classical
  by_contra H
  push Not at H
  -- from any level `N`, a vector vanishing below `N` that is not approximable to order `N'`
  have claim : ∀ N, ∃ N', N < N' ∧ ∃ u : ℕ → F, (∀ j < N, u j = 0) ∧ ¬ Approx E N' u := by
    intro N
    obtain ⟨v, hvN, hvE⟩ := H N
    have : ¬ ∀ n, Approx E n v := fun h => hvE (hclosed v h)
    push Not at this
    obtain ⟨n, hn⟩ := this
    exact ⟨max n (N + 1), by omega, v, hvN, fun hA => hn (hA.mono (le_max_left _ _))⟩
  choose! nxt hnxt u hu0 hu2 using claim
  let n : ℕ → ℕ := fun k => nxt^[k] 0
  have hn_succ : ∀ k, n (k + 1) = nxt (n k) := fun k => Function.iterate_succ_apply' _ _ _
  have hn_mono : StrictMono n := strictMono_nat_of_lt_succ fun k => by
    rw [hn_succ]; exact hnxt _
  have hn_ge : ∀ k, k ≤ n k := fun k => hn_mono.le_apply
  let w : ℕ → ℕ → F := fun k => u (n k)
  -- the embedding `F^ℕ → F^ℕ`, `a ↦ ∑ₖ aₖ wₖ` (blocks are disjoint and locally finite)
  let Φ : (ℕ → F) →ₗ[F] (ℕ → F) :=
    { toFun := fun a j => ∑ k ∈ Finset.range (j + 1), a k * w k j
      map_add' := fun a b => funext fun j => by
        simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun j => by
        simp [Finset.mul_sum, mul_assoc] }
  have hΦ : ∀ a : ℕ → F, Φ a ∈ E → a = 0 := by
    intro a ha
    by_contra hne
    have hex : ∃ i, a i ≠ 0 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; exact ⟨i, hi⟩
    let i := Nat.find hex
    have hai : a i ≠ 0 := Nat.find_spec hex
    have hlt : ∀ k < i, a k = 0 := fun k hk => by
      have := Nat.find_min hex hk; push Not at this; exact this
    -- below `n (i+1)`, `Φ a` is `a i • w i`
    have hagree : ∀ j < n (i + 1), Φ a j = a i * w i j := by
      intro j hj
      change ∑ k ∈ Finset.range (j + 1), a k * w k j = _
      by_cases hij : i ≤ j
      · rw [Finset.sum_eq_single i]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hk | hk
          · simp [hlt k hk]
          · have : w k j = 0 := hu0 (n k) j (lt_of_lt_of_le hj (hn_mono.monotone hk))
            simp [this]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      · have hw : w i j = 0 := hu0 (n i) j (by have := hn_ge i; omega)
        rw [hw, mul_zero]
        refine Finset.sum_eq_zero fun k hk => ?_
        have : k < i := by rw [Finset.mem_range] at hk; omega
        simp [hlt k this]
    apply hu2 (n i)
    rw [← hn_succ]
    refine ⟨(a i)⁻¹ • Φ a, E.smul_mem _ ha, fun j hj => ?_⟩
    simp [hagree j hj, hai, w]
  have hinj : Function.Injective (E.mkQ ∘ₗ Φ) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    exact hΦ a ((Submodule.Quotient.mk_eq_zero E).mp ha)
  have := LinearMap.rank_le_of_injective _ hinj
  exact absurd (lt_of_lt_of_le aleph0_lt_rank_fun (this.trans hcount)) (lt_irrefl _)

end SeqLC

end DartLean
