module

public import DartLean.Slop.Rings.R_144.Localization
public import DartLean.Slop.CommutativeAlgebra.SquareRootDomains
public import Mathlib.RingTheory.DedekindDomain.Basic

@[expose] public section

/-!
# `R_144` is one-dimensional, square-root closed, with `Frac R_144 = F144` algebraically closed

Shared facts about Osofsky's ring `R_144 = D₁ ∩ D₂` (Shores–Wiegand, J. Algebra **32** (1974),
Example 4.4), used by several cells (and by the related rings `R_145`, `R_147`):

* `R_144_isMaximal_of_isPrime` — every nonzero prime is maximal (`M144` or `M144sec`): a nonzero
  prime `P ⊆ M144` contains some `b ∉ M144sec`, and `b` divides a power of every `a ∈ M144`
  (both orders are compared with `dvd_of_ord_le`).  Hence `Ring.DimensionLEOne R_144` and
  `ringKrullDim R_144 = 1`.
* `z144_mem_of_isPrime` — `z = x(1−x)` lies in every nonzero prime, so `Spec R_144 = {0, M144,
  M144sec}` with `D(z) = {0}`.
* `R_144_exists_mul_self` — every element is a square (`F144` is algebraically closed and the
  `Dᵢ` are valuation rings).
* `R_144_isFractionRing` / `R_144_fractionRing_isAlgClosed` — `F144 = Frac R_144` (every `f` is
  `zⁿ f / zⁿ` with `zⁿ f ∈ R_144`), algebraically closed.
* `R_144_jac_*` — `M144 ⊓ M144sec` is a nonzero idempotent ideal inside the Jacobson radical.
-/

noncomputable section

namespace DartLean

variable {prm : R_144.Param}

open HahnSeries

/-! ### Nonzero primes are maximal -/

/-- **Every nonzero prime of `R_144` is maximal.** -/
theorem R_144_isMaximal_of_isPrime {P : Ideal (R_144 prm)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) :
    P.IsMaximal := by
  obtain ⟨m, hm, hPm⟩ := P.exists_le_maximal hP.ne_top
  rcases isMaximal_eq hm with rfl | rfl
  · have hn2 : ¬ P ≤ M144sec prm := fun h2 => not_le_and_le hP hP0 hPm h2
    obtain ⟨b, hbP, hbM⟩ := Set.not_subset.mp hn2
    have hb0 : b ≠ 0 := by rintro rfl; exact hbM (M144sec prm).zero_mem
    suffices h : M144 prm ≤ P by rw [le_antisymm hPm h]; exact M144_isMaximal
    intro a ha
    by_cases ha0 : a = 0
    · rw [ha0]; exact P.zero_mem
    have h1 : 0 < ord1 a := (mem_M144_iff_ord1 ha0).mp ha
    obtain ⟨n, hn⟩ := exists_nat_gt (ord1 b / ord1 a)
    have hn' : ord1 b ≤ n * ord1 a := ((div_lt_iff₀ h1).mp hn).le
    have hdvd : b ∣ a ^ n := dvd_of_ord_le hb0 (by rw [ord1_pow ha0]; exact hn')
      (by rw [ord2_eq_zero_of_notMem_M144sec hb0 hbM]; exact ord2_nonneg (pow_ne_zero n ha0))
    exact hP.mem_of_pow_mem n (Ideal.mem_of_dvd _ hdvd hbP)
  · have hn1 : ¬ P ≤ M144 prm := fun h1 => not_le_and_le hP hP0 h1 hPm
    obtain ⟨b, hbP, hbM⟩ := Set.not_subset.mp hn1
    have hb0 : b ≠ 0 := by rintro rfl; exact hbM (M144 prm).zero_mem
    suffices h : M144sec prm ≤ P by rw [le_antisymm hPm h]; exact M144sec_isMaximal
    intro a ha
    by_cases ha0 : a = 0
    · rw [ha0]; exact P.zero_mem
    have h2 : 0 < ord2 a := (mem_M144sec_iff_ord2 ha0).mp ha
    obtain ⟨n, hn⟩ := exists_nat_gt (ord2 b / ord2 a)
    have hn' : ord2 b ≤ n * ord2 a := ((div_lt_iff₀ h2).mp hn).le
    have hdvd : b ∣ a ^ n := dvd_of_ord_le hb0
      (by rw [ord1_eq_zero_of_notMem_M144 hbM]; exact ord1_nonneg (pow_ne_zero n ha0))
      (by rw [ord2_pow ha0]; exact hn')
    exact hP.mem_of_pow_mem n (Ideal.mem_of_dvd _ hdvd hbP)

instance R_144_dimensionLEOne : Ring.DimensionLEOne (R_144 prm) :=
  ⟨fun hP0 hP => R_144_isMaximal_of_isPrime hP hP0⟩

theorem R_144_not_isField : ¬ IsField (R_144 prm) := by
  intro h
  obtain ⟨b, hb⟩ := h.mul_inv_cancel x_R144_ne_zero
  exact R_144_x_not_isUnit (isUnit_iff_exists_inv.mpr ⟨b, hb⟩)

theorem z144_ne_zero : z144 prm ≠ 0 := fun h => incl144_z144_ne_zero (by rw [h, map_zero])

/-- **`z = x(1−x)` lies in every nonzero prime.** -/
theorem z144_mem_of_isPrime {P : Ideal (R_144 prm)} (hP : P.IsPrime) (hP0 : P ≠ ⊥) : z144 prm ∈ P :=
    by
  obtain ⟨a, haP, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
  obtain ⟨n, c, hnc⟩ := exists_pow_z144_eq_mul ha
  exact hP.mem_of_pow_mem n (hnc ▸ P.mul_mem_right c haP)

theorem z144_mem_M144 : z144 prm ∈ M144 prm := (M144 prm).mul_mem_right _ x_R144_mem_M144

theorem z144_mem_M144sec : z144 prm ∈ M144sec prm := (M144sec prm).mul_mem_left _ y_R144_mem_M144sec

/-! ### Square roots -/

/-- **Every element of `R_144` is a square.**  `F144` is algebraically closed, and both `Dᵢ` are
valuation rings, hence closed under square roots. -/
theorem R_144_exists_mul_self (a : R_144 prm) : ∃ b : R_144 prm, b * b = a := by
  have := F144_isAlgClosed
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (incl144 prm a) two_pos
  have hrr : r * r = incl144 prm a := by rw [← sq]; exact hr
  have h1 : r ∈ D144₁ :=
    ValuationSubring.mem_of_mul_self_mem D144₁ (hrr ▸ incl144_mem_D144₁ a)
  have h2 : r ∈ D144₂ prm :=
    ValuationSubring.mem_of_mul_self_mem (D144₂ prm) (hrr ▸ incl144_mem_D144₂ a)
  exact ⟨⟨r, h1, h2⟩, incl144_injective (by rw [map_mul]; exact hrr)⟩

/-! ### `F144` is the fraction field -/

/-- Every `f ∈ F144` becomes an element of `R_144` after multiplying by a power of `z`. -/
theorem exists_pow_z144_mul_mem (f : F144) :
    ∃ (n : ℕ) (c : R_144 prm), incl144 prm c = incl144 prm (z144 prm) ^ n * f := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, 0, by simp⟩
  have hsf : (phi144 prm).symm f ≠ 0 := by simpa using hf
  obtain ⟨n, hn⟩ := exists_nat_ge (max (-f.order) (-((phi144 prm).symm f).order))
  have hn1 : -f.order ≤ (n : ℚ) := le_trans (le_max_left _ _) hn
  have hn2 : -((phi144 prm).symm f).order ≤ (n : ℚ) := le_trans (le_max_right _ _) hn
  have hzn : incl144 prm (z144 prm) ^ n ≠ 0 := pow_ne_zero _ incl144_z144_ne_zero
  have hozn : (incl144 prm (z144 prm) ^ n).order = (n : ℚ) := by
    rw [order_pow_of_ne_zero incl144_z144_ne_zero, order_incl144_z144, nsmul_eq_mul, mul_one]
  have hne : incl144 prm (z144 prm) ^ n * f ≠ 0 := mul_ne_zero hzn hf
  have hs : (phi144 prm).symm (incl144 prm (z144 prm) ^ n * f) = incl144 prm (z144 prm) ^ n *
      (phi144 prm).symm f := by
    rw [map_mul, map_pow, phi144_symm_incl144_z144]
  refine ⟨n, ⟨_, mem_R_144_of_order hne ?_ ?_⟩, rfl⟩
  · rw [HahnSeries.order_mul hzn hf, hozn]; linarith
  · rw [hs, HahnSeries.order_mul hzn hsf, hozn]; linarith

/-- **`F144` is the fraction field of `R_144`** (for the inclusion `incl144`). -/
theorem R_144_isFractionRing :
    letI : Algebra (R_144 prm) F144 := (incl144 prm).toAlgebra
    IsFractionRing (R_144 prm) F144 := by
  let _ : Algebra (R_144 prm) F144 := (incl144 prm).toAlgebra
  have : FaithfulSMul (R_144 prm) F144 :=
    (faithfulSMul_iff_algebraMap_injective (R_144 prm) F144).mpr incl144_injective
  refine IsFractionRing.of_field (R_144 prm) F144 fun f => ?_
  obtain ⟨n, c, hc⟩ := exists_pow_z144_mul_mem f
  refine ⟨c, z144 prm ^ n, ?_⟩
  change f = incl144 prm c / (incl144 prm) (z144 prm ^ n)
  rw [hc, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ incl144_z144_ne_zero)]

/-- **The fraction field of `R_144` is algebraically closed.** -/
instance R_144_fractionRing_isAlgClosed : IsAlgClosed (FractionRing (R_144 prm)) := by
  let _ : Algebra (R_144 prm) F144 := (incl144 prm).toAlgebra
  have := R_144_isFractionRing (prm := prm)
  have := F144_isAlgClosed
  exact IsAlgClosed.of_ringEquiv (k := F144) (FractionRing (R_144 prm))
    (IsLocalization.algEquiv (nonZeroDivisors (R_144 prm)) (FractionRing (R_144 prm))
        F144).toRingEquiv.symm

/-! ### The Jacobson radical `M144 ⊓ M144sec` -/

theorem R_144_jac_le_jacobson : M144 prm ⊓ (M144sec prm) ≤ Ideal.jacobson (⊥ : Ideal (R_144 prm)) :=
    by
  refine le_sInf fun m hm => ?_
  rcases isMaximal_eq hm.2 with rfl | rfl
  · exact inf_le_left
  · exact inf_le_right

theorem R_144_jac_ne_bot : M144 prm ⊓ (M144sec prm) ≠ ⊥ := fun h =>
  z144_ne_zero (by
    have : z144 prm ∈ M144 prm ⊓ (M144sec prm) := ⟨z144_mem_M144, z144_mem_M144sec⟩
    rwa [h, Ideal.mem_bot] at this)

/-- **`M144 ⊓ M144sec` is idempotent** (every element is a square of an element of it). -/
theorem R_144_jac_le_mul_self :
    M144 prm ⊓ (M144sec prm) ≤ (M144 prm ⊓ (M144sec prm)) * (M144 prm ⊓ (M144sec prm)) := by
  rintro a ⟨ha1, ha2⟩
  obtain ⟨b, rfl⟩ := R_144_exists_mul_self a
  have hb1 : b ∈ M144 prm := (M144_isPrime_inst.mem_or_mem ha1).elim id id
  have hb2 : b ∈ M144sec prm := (M144sec_isPrime_inst.mem_or_mem ha2).elim id id
  exact Ideal.mul_mem_mul ⟨hb1, hb2⟩ ⟨hb1, hb2⟩

end DartLean
