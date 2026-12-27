module

public import DartLean.Slop.Rings.R_131.Spec
public import Mathlib.RingTheory.KrullDimension.Zero

@[expose] public section

open MvPolynomial

namespace DartLean

namespace R_131

/-! # `dim R_131 = 1`

With `Spec.lean`'s classification of the primes of `T` disjoint from `S` in hand, the Krull
dimension of `R_131 = T_S` is immediate: its primes are `⊥` and the `pᵢ T_S`, the latter are
pairwise incomparable (because `xᵢ² ∈ pᵢ` but `xᵢ² ∉ pⱼ` for `j ≠ i`) and hence maximal, and
`R_131` is not a field.

This is DART's recorded Krull dimension for `RING_000131`; it is re-exported at the bottom of
this file as `R_131_krullDim_eq`, which is used to show `R_131` is catenary. -/

theorem Xsq_notMem_p131 {i j : ℕ} (h : i ≠ j) : Xsq i ∉ p131 j := by
  rw [mem_p131, coe_Xsq, X_dvd_iff_support]
  intro hc
  have hmem : (Finsupp.single i 2 : ℕ →₀ ℕ) ∈ ((X i : MvPolynomial ℕ ℚ) ^ 2).support := by
    rw [MvPolynomial.mem_support_iff, coeff_X_sq, ite_eq_left rfl]
    norm_num
  have h1 := hc _ hmem
  rw [Finsupp.single_apply, ite_eq_right (Ne.symm h)] at h1
  omega

/-- Every nonzero prime of `T_S` contracts to one of the `pᵢ`. -/
theorem exists_comap_eq {Q : Ideal (Localization S_131)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    ∃ i, Ideal.comap (algebraMap T131sub (Localization S_131)) Q = p131 i := by
  have hq : (Ideal.comap (algebraMap T131sub (Localization S_131)) Q).IsPrime :=
    Ideal.IsPrime.comap _
  have hqS : ∀ s ∈ S_131, s ∉ Ideal.comap (algebraMap T131sub (Localization S_131)) Q := by
    intro s hs hmem
    exact hQ.ne_top (Ideal.eq_top_of_isUnit_mem Q hmem
      (IsLocalization.map_units (Localization S_131) (⟨s, hs⟩ : S_131)))
  have hq0 : Ideal.comap (algebraMap T131sub (Localization S_131)) Q ≠ ⊥ := by
    intro h
    apply hQ0
    rw [← IsLocalization.map_under S_131 (Localization S_131) Q]
    rw [show Ideal.under T131sub Q
        = Ideal.comap (algebraMap T131sub (Localization S_131)) Q from rfl, h, Ideal.map_bot]
  exact prime_eq_p131 hq hqS hq0

/-- **Every nonzero prime of `R_131` is maximal.** -/
theorem isMaximal_of_isPrime {Q : Ideal (Localization S_131)} (hQ : Q.IsPrime) (hQ0 : Q ≠ ⊥) :
    Q.IsMaximal := by
  obtain ⟨M, hM, hQM⟩ := Ideal.exists_le_maximal Q hQ.ne_top
  have hM0 : M ≠ ⊥ := fun h => hQ0 (le_bot_iff.mp (h ▸ hQM))
  obtain ⟨i, hi⟩ := exists_comap_eq hQ hQ0
  obtain ⟨j, hj⟩ := exists_comap_eq hM.isPrime hM0
  have hle : p131 i ≤ p131 j := by
    rw [← hi, ← hj]
    exact Ideal.comap_mono hQM
  have hij : i = j := by
    by_contra hne
    exact Xsq_notMem_p131 hne (hle (Xsq_mem_p131 i))
  have hQM' : Q = M := by
    rw [← IsLocalization.map_under S_131 (Localization S_131) Q,
      ← IsLocalization.map_under S_131 (Localization S_131) M]
    congr 1
    rw [show Ideal.under T131sub Q
        = Ideal.comap (algebraMap T131sub (Localization S_131)) Q from rfl,
      show Ideal.under T131sub M
        = Ideal.comap (algebraMap T131sub (Localization S_131)) M from rfl, hi, hj, hij]
  rwa [hQM']

/-- `pᵢ` is disjoint from `S`, by construction. -/
theorem disjoint_S_p131 (i : ℕ) : Disjoint (S_131 : Set T131sub) (p131 i : Set T131sub) := by
  rw [Set.disjoint_left]
  intro s hs hmem
  exact hs i (mem_p131.mp hmem)

/-- `R_131` is not a field: `p₀ T_S` is a prime ideal that is neither `⊥` nor `⊤`. -/
theorem not_isField : ¬ IsField (Localization S_131) := by
  intro h
  have hprime : (Ideal.map (algebraMap T131sub (Localization S_131)) (p131 0)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint S_131 (Localization S_131) (p131 0)
      (p131_isPrime 0) (disjoint_S_p131 0)
  have hmem : algebraMap T131sub (Localization S_131) (Xsq 0)
      ∈ Ideal.map (algebraMap T131sub (Localization S_131)) (p131 0) :=
    Ideal.mem_map_of_mem _ (Xsq_mem_p131 0)
  have hne : algebraMap T131sub (Localization S_131) (Xsq 0) ≠ 0 := by
    intro hc
    have hinj := IsLocalization.injective (Localization S_131) S_131_le_nonZeroDivisors
    have : Xsq 0 = 0 := hinj (by rw [hc, map_zero])
    have h2 : ((Xsq 0 : T131sub) : MvPolynomial ℕ ℚ) = 0 := congrArg Subtype.val this
    rw [coe_Xsq] at h2
    exact (pow_ne_zero 2 (MvPolynomial.X_ne_zero (R := ℚ) (s := 0))) h2
  obtain ⟨b, hb⟩ := h.mul_inv_cancel hne
  exact hprime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem ⟨⟨_, b, hb, by rw [mul_comm]; exact hb⟩,
    rfl⟩)

/-- **`dim R_131 = 1`**. -/
theorem ringKrullDim_eq_one : ringKrullDim (Localization S_131) = 1 := by
  have : IsDomain (Localization S_131) := R_131_isDomain
  refine eq_of_le_of_not_lt ?_ fun h' => not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    exact Ring.krullDimLE_one_iff_of_noZeroDivisors.mpr
      fun p hp0 hpp => isMaximal_of_isPrime hpp hp0
  · have h'' : ringKrullDim (Localization S_131) ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

end R_131

end DartLean
