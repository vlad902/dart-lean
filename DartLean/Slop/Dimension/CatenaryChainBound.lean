module

public import DartLean.Slop.Dimension.CatenaryLowDim

@[expose] public section

namespace DartLean

/-! # Catenary orders have bounded chains between a fixed pair

In `IsCatenaryOrder` (the pair-local reading of DART's `PROP_000131`, see
`DartLean/Slop/RingProperties/P_131/Def.lean`) the *existence* conjunct lets one splice: any chain
from `p` to `q` can be replaced, step by step, by a saturated chain that is at least as long, and
the *uniqueness* conjunct then pins that length.  Consequently

> in a catenary order the lengths of the chains from `p` to `q` are bounded by the length of the
> (unique) saturated chain from `p` to `q`.

Contrapositive (`not_isCatenaryOrder_of_unbounded_chains`): **a pair admitting arbitrarily long
chains witnesses non-catenarity**.  This is the refutation shape for `RING_000088`
(`ℝ[x₁, x₂, x₃, …]`), DART's only recorded non-catenary ring — and note that it needs no covering
relations at all, only ordinary strictly increasing chains between one fixed pair. -/

section

variable {α : Type*} [PartialOrder α]

/-- Splicing two saturated chains at a common endpoint gives a saturated chain. -/
theorem IsSaturatedChain.smash {p q r : α} {u v : LTSeries α} (hu : IsSaturatedChain p q u)
    (hv : IsSaturatedChain q r v) (h : u.last = v.head) :
    IsSaturatedChain p r (u.smash v h) := by
  have himp : ∀ i : Fin (u.length + v.length),
      (u.smash v h) i.castSucc ⋖ (u.smash v h) i.succ := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_)
    · rw [RelSeries.smash_castAdd, RelSeries.smash_succ_castAdd]
      exact hu.2.2 j
    · rw [RelSeries.smash_natAdd, RelSeries.smash_succ_natAdd]
      exact hv.2.2 j
  exact ⟨by simpa using hu.1, by simpa using hv.2.1, fun i => himp i⟩

/-- **In a catenary order, a saturated chain from `p` to `q` is at least as long as every chain
from `p` to `q`.**

Walking along `t`, each step `t i < t (i+1)` is filled in by a saturated chain of length `≥ 1`
(existence conjunct) and spliced onto what has been built so far; the uniqueness conjunct then
identifies the result's length with `s.length`. -/
theorem IsCatenaryOrder.length_le_of_isSaturatedChain (hcat : IsCatenaryOrder α)
    {p q : α} {s : LTSeries α} (hs : IsSaturatedChain p q s)
    (t : LTSeries α) (h1 : t.head = p) (h2 : t.last = q) : t.length ≤ s.length := by
  have key : ∀ (m : ℕ) (hm : m < t.length + 1), ∃ u : LTSeries α,
      IsSaturatedChain p (t ⟨m, hm⟩) u ∧ m ≤ u.length := by
    intro m
    induction m with
    | zero =>
      intro hm
      refine ⟨RelSeries.singleton _ p, ⟨rfl, ?_, fun i => i.elim0⟩, Nat.zero_le _⟩
      exact h1.symm
    | succ n ih =>
      intro hm
      obtain ⟨u, hu, hlen⟩ := ih (by omega)
      have hlt : t ⟨n, by omega⟩ < t ⟨n + 1, hm⟩ :=
        t.strictMono (show (⟨n, by omega⟩ : Fin (t.length + 1)) < ⟨n + 1, hm⟩ by
          simp [Fin.lt_def])
      obtain ⟨v, hv⟩ := hcat.1 _ _ hlt.le
      have hvpos : 0 < v.length := by
        rcases Nat.eq_zero_or_pos v.length with h0 | h0
        · exact absurd (hv.eq_of_length_eq_zero h0) hlt.ne
        · exact h0
      have hconn : u.last = v.head := by rw [hu.2.1, hv.1]
      exact ⟨u.smash v hconn, hu.smash hv hconn, by
        change n + 1 ≤ u.length + v.length
        omega⟩
  obtain ⟨u, hu, hlen⟩ := key t.length (by omega)
  have hq : t ⟨t.length, by omega⟩ = q := h2
  rw [hq] at hu
  rw [hcat.2 p q s u hs hu]
  exact hlen

/-- **A pair with arbitrarily long chains between it makes the order non-catenary.** -/
theorem not_isCatenaryOrder_of_unbounded_chains {p q : α}
    (h : ∀ n : ℕ, ∃ t : LTSeries α, t.head = p ∧ t.last = q ∧ n ≤ t.length) :
    ¬ IsCatenaryOrder α := by
  intro hcat
  obtain ⟨t₀, ht₀1, ht₀2, -⟩ := h 0
  have hpq : p ≤ q := by
    rw [← ht₀1, ← ht₀2]
    exact t₀.head_le_last
  obtain ⟨s, hs⟩ := hcat.1 p q hpq
  obtain ⟨t, ht1, ht2, htlen⟩ := h (s.length + 1)
  have := hcat.length_le_of_isSaturatedChain hs t ht1 ht2
  omega

end

end DartLean
