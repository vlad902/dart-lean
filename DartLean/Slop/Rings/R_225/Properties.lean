module

public import DartLean.Slop.Rings.R_225.Def
public import DartLean.Slop.Rings.R_155.ZeroDivisorPair
public import DartLean.RingProperties.P_1.Def
public import DartLean.RingProperties.P_10.Def
public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.RingProperties.P_143.Def

@[expose] public section

/-! # Properties of continuous germs -/

namespace DartLean

@[dart_ring_property]
theorem P_1_R_225 : P_1 R_225 := ⟨⟨mul_comm⟩⟩

@[dart_ring_property]
theorem P_10_R_225 : P_10 R_225 := by
  refine ⟨fun a ⟨n, hn⟩ => R_225.val_injective ?_⟩
  obtain ⟨f, _, hf⟩ := R_225.exists_rep a
  have hp := congrArg R_225.val hn
  rw [map_pow, hf, ← Filter.Germ.coe_pow, map_zero] at hp
  exact hf.trans (Filter.Germ.coe_eq.mpr ((Filter.Germ.coe_eq.mp hp).mono
    fun t ht => (pow_eq_zero_iff'.mp (show f t ^ n = 0 from ht)).1))

@[dart_ring_property]
theorem P_23_R_225 : P_23 R_225 := inferInstanceAs (IsLocalRing R_225)

namespace R_225
open Filter Topology
open R_155.Domain

private noncomputable def a : R_225 := ofSmooth (gmk fR fR_smoothNear0)

private theorem a_ne_zero : a ≠ 0 :=
  fun h => gmk_fR_ne_zero (ofSmooth_injective (h.trans (map_zero ofSmooth).symm))

/-- A vanishing germ is the difference of the squares of the square roots of its
positive and negative parts. Both square roots vanish at zero. -/
theorem maximalIdeal_sq :
    IsLocalRing.maximalIdeal R_225 ^ 2 = IsLocalRing.maximalIdeal R_225 := by
  let m := IsLocalRing.maximalIdeal R_225
  rw [pow_two]
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  obtain ⟨f, hf, hrep⟩ := exists_rep x
  have hf0 : f 0 = 0 := by
    have h := (mem_maximalIdeal_iff x).mp hx
    change evalGerm (val x) = 0 at h
    rwa [hrep] at h
  let g : ℝ → ℝ := fun t => Real.sqrt (max (f t) 0)
  let k : ℝ → ℝ := fun t => Real.sqrt (max (-f t) 0)
  have hg : ContinuousNearZero g := hf.mono fun _ h => (h.max continuousAt_const).sqrt
  have hk : ContinuousNearZero k := hf.mono fun _ h => (h.neg.max continuousAt_const).sqrt
  have hgm : mk g hg ∈ m := (mem_maximalIdeal_iff _).mpr (by simp [g, hf0])
  have hkm : mk k hk ∈ m := (mem_maximalIdeal_iff _).mpr (by simp [k, hf0])
  have he : x = mk g hg * mk g hg - mk k hk * mk k hk := by
    apply val_injective
    rw [hrep, map_sub, map_mul, map_mul]
    change (↑f : Germ (𝓝 (0 : ℝ)) ℝ) = ↑g * ↑g - ↑k * ↑k
    rw [← Germ.coe_mul, ← Germ.coe_mul, ← Germ.coe_sub]
    congr 1
    funext t
    change f t = g t * g t - k t * k t
    rw [← sq, ← sq, Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)]
    rcases le_total (f t) 0 with ht | ht
    · rw [max_eq_right ht, max_eq_left (neg_nonneg.mpr ht), zero_sub, neg_neg]
    · rw [max_eq_left ht, max_eq_right (neg_nonpos.mpr ht), sub_zero]
  rw [he]
  exact (m * m).sub_mem (Ideal.mul_mem_mul hgm hgm) (Ideal.mul_mem_mul hkm hkm)

private theorem a_mem_pow (n : ℕ) : a ∈ IsLocalRing.maximalIdeal R_225 ^ n := by
  let m := IsLocalRing.maximalIdeal R_225
  have ha : a ∈ m := (mem_maximalIdeal_iff _).mpr (by
    change fR 0 = 0
    exact expNegInvGlue.zero_of_nonpos le_rfl)
  cases n with
  | zero => simp
  | succ n =>
    have hp (k : ℕ) : m ^ (k + 1) = m := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← pow_two, maximalIdeal_sq]
    rw [hp]
    exact ha

end R_225

@[dart_ring_property]
theorem not_P_143_R_225 : ¬ P_143 R_225 := by
  rintro ⟨_, _, h⟩
  apply R_225.a_ne_zero
  apply h.toIsHausdorff.haus
  intro n
  simpa only [SModEq.sub_mem, sub_zero, smul_eq_mul, ← Ideal.one_eq_top, mul_one] using R_225.a_mem_pow n

end DartLean
