module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-! # Decreasing cosets in a complete module with finite-dimensional layers

A Mittag-Leffler argument, phrased inside a single module `M` so that no dependent inverse system
is needed.

Let `U 0, U 1, …` be submodules of a vector space `M` with every `M ⧸ U n` finite-dimensional,
and suppose `M` is complete for them: a sequence `x` with `x (n+1) - x n ∈ U n` has a limit `y`
(`y - x n ∈ U n` for all `n`).  Then every decreasing sequence of cosets `c n + D n` with
`U n ≤ D n` has nonempty intersection (`exists_forall_sub_mem`).

Proof: the cosets `c k + (D k ⊔ U n)` (`k ≥ n`) decrease in `k`, and their directions stabilize
because `M ⧸ U n` is Artinian.  The stable cosets `F n` satisfy `F n = F (n+1) + U n`, so a
compatible sequence `x n ∈ F n` can be chosen step by step; its limit lies in every `c n + D n`. -/

namespace DartLean

namespace R_101639

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]

/-- `c` is decreasing along `D`: `c k - c m ∈ D m` for `m ≤ k`. -/
theorem sub_mem_of_le {D : ℕ → Submodule K M} {c : ℕ → M} (hD : ∀ n, D (n + 1) ≤ D n)
    (hc : ∀ n, c (n + 1) - c n ∈ D n) {m k : ℕ} (hmk : m ≤ k) : c k - c m ∈ D m := by
  induction k, hmk using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    have hDk : D k ≤ D m := antitone_nat_of_succ_le hD hmk
    have := (D m).add_mem (hDk (hc k)) ih
    rwa [sub_add_sub_cancel] at this

theorem antitone_D {D : ℕ → Submodule K M} (hD : ∀ n, D (n + 1) ≤ D n) : Antitone D :=
  antitone_nat_of_succ_le hD

/-- **Decreasing cosets in a complete module meet.** -/
theorem exists_forall_sub_mem (U D : ℕ → Submodule K M) (c : ℕ → M)
    (hfin : ∀ n, FiniteDimensional K (M ⧸ U n))
    (hcomplete : ∀ x : ℕ → M, (∀ n, x (n + 1) - x n ∈ U n) → ∃ y, ∀ n, y - x n ∈ U n)
    (hUD : ∀ n, U n ≤ D n) (hD : ∀ n, D (n + 1) ≤ D n) (hc : ∀ n, c (n + 1) - c n ∈ D n) :
    ∃ y, ∀ n, y - c n ∈ D n := by
  have hDa := antitone_D hD
  -- the directions `Q n k = D k ⊔ U n` stabilize in `k`
  have hstab : ∀ n, ∃ N, n ≤ N ∧ ∀ k, N ≤ k → D k ⊔ U n = D N ⊔ U n := by
    intro n
    have := hfin n
    let f : ℕ →o (Submodule K (M ⧸ U n))ᵒᵈ :=
      ⟨fun k => OrderDual.toDual ((D k ⊔ U n).map (U n).mkQ), fun a b hab =>
        Submodule.map_mono (sup_le_sup_right (hDa hab) _)⟩
    obtain ⟨N, hN⟩ := IsArtinian.monotone_stabilizes f
    refine ⟨max N n, le_max_right _ _, fun k hk => ?_⟩
    have h1 := hN k ((le_max_left _ _).trans hk)
    have h2 := hN (max N n) (le_max_left _ _)
    have hk' : (D k ⊔ U n).map (U n).mkQ = (D (max N n) ⊔ U n).map (U n).mkQ := by
      have := h1.symm.trans h2
      exact this
    have e1 := congrArg (Submodule.comap (U n).mkQ) hk'
    rw [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ] at e1
    simpa [sup_comm (U n)] using e1
  choose N hNn hN using hstab
  -- `F n = c (N n) + (D (N n) ⊔ U n)`
  let F : ℕ → Set M := fun n => {x | x - c (N n) ∈ D (N n) ⊔ U n}
  -- membership in `F n` can be tested at any later index `k ≥ N n`
  have hF : ∀ n k, N n ≤ k → ∀ x, x ∈ F n ↔ x - c k ∈ D k ⊔ U n := by
    intro n k hk x
    have hck : c k - c (N n) ∈ D (N n) ⊔ U n :=
      Submodule.mem_sup_left (sub_mem_of_le hD hc hk)
    simp only [F, Set.mem_ofPred_eq]
    rw [hN n k hk]
    constructor
    · intro h
      have := sub_mem h hck
      rwa [sub_sub_sub_cancel_right] at this
    · intro h
      have := add_mem h hck
      rwa [sub_add_sub_cancel] at this
  -- the step `F n ∋ x ↦ x' ∈ F (n+1)` with `x' - x ∈ U n`
  have hstep : ∀ n, ∀ x ∈ F n, ∃ x' ∈ F (n + 1), x' - x ∈ U n := by
    intro n x hx
    let k := max (N n) (N (n + 1))
    have hx' := (hF n k (le_max_left _ _) x).mp hx
    obtain ⟨d, hd, u, hu, hdu⟩ := Submodule.mem_sup.mp hx'
    refine ⟨c k + d, ?_, ?_⟩
    · rw [hF (n + 1) k (le_max_right _ _)]
      simpa using Submodule.mem_sup_left hd
    · have : c k + d - x = -u := by
        have hx2 : x = d + u + c k := by rw [hdu]; abel
        rw [hx2]; abel
      rw [this]
      exact neg_mem hu
  choose g hgF hgU using hstep
  let xs : ∀ n, {x // x ∈ F n} := fun n =>
    Nat.rec (motive := fun n => {x // x ∈ F n}) ⟨c (N 0), by simp [F]⟩
      (fun n p => ⟨g n p.val p.property, hgF n p.val p.property⟩) n
  have hxs : ∀ n, (xs (n + 1)).val - (xs n).val ∈ U n := fun n => hgU n (xs n).val (xs n).property
  obtain ⟨y, hy⟩ := hcomplete (fun n => (xs n).val) hxs
  refine ⟨y, fun n => ?_⟩
  have h1 : (xs n).val - c (N n) ∈ D (N n) ⊔ U n := (xs n).property
  have h2 : D (N n) ⊔ U n ≤ D n := sup_le (hDa (hNn n)) (hUD n)
  have h3 : c (N n) - c n ∈ D n := sub_mem_of_le hD hc (hNn n)
  have := add_mem (add_mem (hUD n (hy n)) (h2 h1)) h3
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at this

end R_101639

end DartLean
