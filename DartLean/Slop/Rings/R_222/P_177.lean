module

public import DartLean.Slop.Rings.R_222.MatrixUnits
public import DartLean.Slop.RingProperties.P_177.Def

@[expose] public section

namespace DartLean

open EndFinsupp

/-! # `RING_000222` is left semi-Artinian (`PROP_000177`)

A direct argument.  Let `N ≠ R` be a left ideal.  It suffices to find `x ∉ N` with
`r x ∈ ℚ x + N` for every `r ∈ R`: then `N + Rx` covers `N` (`covBy_of_scalar`).

* If some row piece `E_{kk} y` is not in `N`, take the least such `k` and `x = E_{kk} y`.  For
  `r ∈ R`, `r E_{kk} - r_{kk} E_{kk}` has nonzero rows only above row `k`, so it is
  `∑_{i<k} E_{ii} (r E_{kk} - r_{kk} E_{kk})`; hence `r x - r_{kk} x ∈ N` by minimality of `k`.
* Otherwise every `E_{kk} y ∈ N`, so `N ⊇ I` (every element of `I` is `∑_{i<n} E_{ii} z`); take
  `x = 1`, as `r - c ∈ I` for the scalar part `c` of `r`.

(DART's informal proof instead uses right T-nilpotence of `J` and that `R/J ≅ R_209` is
semi-Artinian; the direct route needs no module theory.) -/

namespace R_222.SemiNA

/-- If `x ∉ N` and `R x ⊆ ℚ x + N`, then `N ⊔ Rx` covers `N`. -/
theorem covBy_of_scalar (N : Ideal R_222) (x : R_222) (hx : x ∉ N)
    (h : ∀ r : R_222, ∃ q : ℚ, r * x - algebraMap ℚ R_222 q * x ∈ N) :
    N ≤ N ⊔ Ideal.span {x} ∧ N ⊔ Ideal.span {x} ≠ N ∧
      ∀ M' : Ideal R_222, N ≤ M' → M' ≤ N ⊔ Ideal.span {x} →
        M' = N ∨ M' = N ⊔ Ideal.span {x} := by
  refine ⟨le_sup_left, fun he => hx (he ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self x)),
    fun M' hNM' hM' => ?_⟩
  by_cases hxM' : x ∈ M'
  · exact Or.inr (le_antisymm hM' (sup_le hNM' ((Ideal.span_singleton_le_iff_mem _).mpr hxM')))
  · refine Or.inl (le_antisymm (fun m hm => ?_) hNM')
    obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp (hM' hm)
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    obtain ⟨q, hq⟩ := h r
    have hsplit : n + r * x = (n + (r * x - algebraMap ℚ R_222 q * x)) +
        algebraMap ℚ R_222 q * x := by abel
    have hn' : n + (r * x - algebraMap ℚ R_222 q * x) ∈ N := N.add_mem hn hq
    by_cases hq0 : q = 0
    · subst hq0
      rw [map_zero, zero_mul, sub_zero] at hq
      exact N.add_mem hn hq
    · exfalso
      apply hxM'
      have hqx : algebraMap ℚ R_222 q * x ∈ M' := by
        have := M'.sub_mem hm (hNM' hn')
        rwa [hsplit, add_sub_cancel_left] at this
      have := M'.mul_mem_left (algebraMap ℚ R_222 q⁻¹) hqx
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hq0, map_one, one_mul] at this

/-- If `E_{ii} y ∈ N` for all `i < n` and `y`, then `N` contains every `z` whose rows `≥ n`
vanish. -/
theorem mem_of_rows (N : Ideal R_222) (n : ℕ) (hN : ∀ i < n, ∀ y, ek i 1 * y ∈ N) (z : R_222)
    (hz : ∀ i, n ≤ i → ∀ v, R_222.toEnd z v i = 0) : z ∈ N := by
  rw [eq_sum_ek_mul z n hz]
  exact N.sum_mem fun i hi => hN i (Finset.mem_range.mp hi) z

theorem exists_scalar (N : Ideal R_222) (hN : N ≠ ⊤) :
    ∃ x : R_222, x ∉ N ∧ ∀ r : R_222, ∃ q : ℚ, r * x - algebraMap ℚ R_222 q * x ∈ N := by
  classical
  by_cases hex : ∃ k, ∃ y, ek k 1 * y ∉ N
  · set k := Nat.find hex
    obtain ⟨y, hy⟩ := Nat.find_spec hex
    have hlt : ∀ i < k, ∀ y, ek i 1 * y ∈ N := fun i hi y => by
      by_contra hc
      exact Nat.find_min hex hi ⟨y, hc⟩
    refine ⟨ek k 1 * y, hy, fun r => ⟨entry (R_222.toEnd r) k k, ?_⟩⟩
    set q := entry (R_222.toEnd r) k k
    have hz : ∀ i, k ≤ i → ∀ v,
        R_222.toEnd (r * ek k 1 - algebraMap ℚ R_222 q * ek k 1) v i = 0 := by
      intro i hi v
      rw [map_sub, LinearMap.sub_apply, Finsupp.sub_apply, map_mul, map_mul, mul_apply_eq_comp,
        mul_apply_eq_comp, toEnd_algebraMap, toEnd_ek, ekEnd_apply]
      have hv : ekEnd k 1 v = v k • Finsupp.single k (1 : ℚ) := by
        rw [ekEnd, rankOne_apply]
      rw [hv, map_smul, Finsupp.smul_apply, smul_eq_mul, ← entry_def]
      rcases eq_or_lt_of_le hi with rfl | hki
      · rw [ite_eq_left rfl]; ring
      · rw [entry_eq_zero r hki, ite_eq_right (by omega)]; ring
    have := mem_of_rows N k hlt ((r * ek k 1 - algebraMap ℚ R_222 q * ek k 1) * y)
      fun i hi v => by rw [map_mul, mul_apply_eq_comp]; exact hz i hi _
    rwa [sub_mul, mul_assoc, mul_assoc] at this
  · push Not at hex
    refine ⟨1, fun h => hN ((Ideal.eq_top_iff_one N).mpr h), fun r => ?_⟩
    obtain ⟨c, n, hn⟩ := (R_222.toEnd_mem r).2
    refine ⟨c, ?_⟩
    rw [mul_one, mul_one]
    refine mem_of_rows N n (fun i _ y => hex i y) _ fun i hi v => ?_
    rw [map_sub, LinearMap.sub_apply, Finsupp.sub_apply, toEnd_algebraMap]
    exact sub_eq_zero.mpr (hn i hi v)

end R_222.SemiNA

open R_222.SemiNA in
/-- **`RING_000222` is left semi-Artinian.** -/
@[dart_ring_property]
theorem P_177_left_R_222 : P_177.left R_222 := by
  intro N hN
  obtain ⟨x, hx, h⟩ := exists_scalar N hN
  exact ⟨_, covBy_of_scalar N x hx h⟩

end DartLean
