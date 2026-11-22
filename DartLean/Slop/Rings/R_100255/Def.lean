module

public import DartLean.Slop.Rings.R_100255.BratteliTowers
public import DartLean.Slop.Rings.R_100255.HahnTruncation
public import DartLean.Slop.RingProperties.P_16.Meta

@[expose] public section

/-! # A fully idempotent ring with unbounded sandwich length

`R = B((t)) = HahnSeries ℤ B`, with `B` the simple locally matricial `ℚ`-algebra of
`DartLean/Slop/Rings/R_100255/BratteliTowers.lean`, is simple, hence fully semiprime (`P_16`). For every `N` the
level series `a = ∑_{i ≥ 0} q_{j₀+i} tⁱ` (`levelSeries`) is not a sum of `N` sandwiches
`x · a · r · a · z`:

* `not_sandwich_levelSeries` (`HahnSandwich.lean`) reduces this to `q_{J}` not being a sum of
  `2N` terms `α · (q_{j₀} + ⋯ + q_{J-1}) · β` in `B((t))` for infinitely many `J`;
* `exists_level_ge_mem_nTermSpan` (`HahnTruncation.lean`) pushes such a decomposition down to a
  finite level `Lvl n` of the Bratteli tower, where both sides are diagonal `0/1` matrices;
* `card_le_of_C_pi_diagonal_mem_nTermSpan` (`HahnMatrixRank.lean`) turns it into a rank
  inequality over the field `ℚ((t))`, which `R_100255.rank_certificate` contradicts.

So the class of fully idempotent rings has no uniform sandwich bound, refuting `MP_6 P_16`
(`not_MP_6_P_16` in `P_16/MetaRefutations.lean`). -/

namespace DartLean

namespace R_100255

open R_100255 Matrix

/-- `q J` is not a sum of `m` terms `α · (tail) · β` in `B((t))`, once the tail starts late. -/
theorem not_mem_nTermSpan_tail (m : ℕ) : ∃ j₀ : ℕ, ∀ J > j₀,
    (HahnSeries.C (q J) : HahnSeries ℤ B) ∉
      nTermSpan m (HahnSeries.C (∑ j ∈ Finset.Ico j₀ J, q j)) := by
  classical
  obtain ⟨j₀, hj₀⟩ := rank_certificate m
  refine ⟨j₀, fun J hJ h ↦ ?_⟩
  obtain ⟨n, hn, yq, yP, hq, hP, hmem⟩ := exists_level_ge_mem_nTermSpan of of_injective
    (fun n n' h y ↦ ⟨lift n n' h y, of_lift n n' h y⟩) exists_of (isIdempotentElem_q J) h J
  obtain ⟨s, hs⟩ := hj₀ J hJ n hn yq yP hq hP
  have hyq : yq = dg (T J (J + 1) n) := of_injective n (by rw [hq, q_eq J n hn])
  set wP : ∀ s : Fin (n + 1), Idx n → ℚ :=
    fun s i ↦ ∑ j ∈ Finset.Ico j₀ J, (T j (j + 1) n).indicator 1 (s, i) with hwP
  have hyP : yP = fun s ↦ diagonal (wP s) := by
    apply of_injective n
    rw [hP]
    have : (fun s ↦ diagonal (wP s)) = ∑ j ∈ Finset.Ico j₀ J, dg (T j (j + 1) n) := by
      funext s
      rw [Finset.sum_apply]
      simp only [dg, hwP]
      rw [← Finset.sum_fn]
      exact map_sum (diagonalAddMonoidHom (Idx n) ℚ) _ _
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [q_eq j n (by simp at hj; omega)]
  subst hyq hyP
  have hcard := card_le_of_C_pi_diagonal_mem_nTermSpan
    (wX := fun s i ↦ (T J (J + 1) n).indicator 1 (s, i)) (wY := wP) hmem s
  rw [card_ne_zero_eq_rank_diagonal, card_ne_zero_eq_rank_diagonal] at hcard
  exact absurd hcard (not_le.mpr hs)

/-- **Unbounded sandwich length in one fully semiprime ring.** For every `N` there is an element
of `B((t))` that is not a sum of `N` sandwiches. -/
theorem exists_not_sandwichLen (N : ℕ) :
    ∃ a : HahnSeries ℤ B, ¬ SandwichLen a N := by
  obtain ⟨j₀, hj₀⟩ := not_mem_nTermSpan_tail (N + N)
  refine ⟨levelSeries fun i ↦ q (j₀ + i), not_sandwich_levelSeries
    (fun i ↦ isIdempotentElem_q _) (fun i j hij ↦ q_mul_q_of_ne (by omega))
    fun i₀ ↦ ⟨i₀, le_rfl, ?_⟩⟩
  have h := hj₀ (j₀ + (i₀ + 1)) (by omega)
  rwa [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at h

/-- `B((t))` is simple, hence fully semiprime. -/
theorem P_16_hahnSeries : P_16.left (HahnSeries ℤ B) :=
  haveI := isSimpleRing_hahnSeries (B := B)
  P_16_of_isSimpleRing

end R_100255

end DartLean
