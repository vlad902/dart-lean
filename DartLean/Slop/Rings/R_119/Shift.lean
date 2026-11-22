module

public import DartLean.Slop.Rings.R_119.NormalForm
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

/-! # Coordinates of the Toeplitz shifts of `RING_000119`

`R = shiftR` (`eₙ ↦ eₙ₊₁`, the image of `y`) and `L = shiftL` (`eₙ ↦ eₙ₋₁`, `e₀ ↦ 0`, the image of
`x`) on `V = ℕ →₀ ℚ`: coordinate formulas, injectivity of `1 + R` and `1 + L`, and the functional
`φ(v) = Σ (−1)ⁱ vᵢ`, which vanishes on the image of `1 + R`. -/

namespace R_119.Shift

open R_119

theorem shiftL_single (n : ℕ) (c : ℚ) :
    shiftL (Finsupp.single n c) = if 1 ≤ n then Finsupp.single (n - 1) c else 0 := by
  have := R_119.NF.shiftL_pow_single 1 n c
  rwa [pow_one] at this

theorem shiftR_apply (v : ℕ →₀ ℚ) (k : ℕ) : shiftR v k = if k = 0 then 0 else v (k - 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply]; split_ifs <;> simp
  | single n c =>
    rw [DartLean.R_119.NF.shiftR_single]
    rcases k with _ | k <;> simp [Finsupp.single_apply]

theorem shiftL_apply (v : ℕ →₀ ℚ) (k : ℕ) : shiftL v k = v (k + 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply]
  | single n c =>
    rw [shiftL_single]
    rcases n with _ | n <;> simp [Finsupp.single_apply]

theorem one_add_shiftR_injective {v : ℕ →₀ ℚ} (h : v + shiftR v = 0) : v = 0 := by
  classical
  by_contra hv
  have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  set m := v.support.min' hs
  have hm : v m ≠ 0 := Finsupp.mem_support_iff.mp (v.support.min'_mem hs)
  have h0 := congrArg (fun w => w m) h
  simp only [Finsupp.add_apply, shiftR_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
  split_ifs at h0 with hm0
  · simp [hm] at h0
  · have : v (m - 1) = 0 := by
      by_contra hne
      have := v.support.min'_le _ (Finsupp.mem_support_iff.mpr hne)
      omega
    rw [this, add_zero] at h0
    exact hm h0

theorem one_add_shiftL_injective {v : ℕ →₀ ℚ} (h : v + shiftL v = 0) : v = 0 := by
  classical
  by_contra hv
  have hs : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  set m := v.support.max' hs
  have hm : v m ≠ 0 := Finsupp.mem_support_iff.mp (v.support.max'_mem hs)
  have h0 := congrArg (fun w => w m) h
  simp only [Finsupp.add_apply, shiftL_apply, Finsupp.coe_zero, Pi.zero_apply] at h0
  have : v (m + 1) = 0 := by
    by_contra hne
    have := v.support.le_max' _ (Finsupp.mem_support_iff.mpr hne)
    omega
  rw [this, add_zero] at h0
  exact hm h0

/-- `φ(v) = Σ (−1)ⁱ vᵢ`. -/
noncomputable def φ : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ := Finsupp.linearCombination ℚ fun i : ℕ => (-1 : ℚ) ^ i

theorem φ_single (n : ℕ) (c : ℚ) : φ (Finsupp.single n c) = c * (-1) ^ n := by
  simp [φ, Finsupp.linearCombination_single, smul_eq_mul]

theorem φ_shiftR (v : ℕ →₀ ℚ) : φ (shiftR v) = -φ v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, neg_add]
  | single n c => rw [DartLean.R_119.NF.shiftR_single, φ_single, φ_single, pow_succ]; ring

theorem φ_one_add_shiftR (v : ℕ →₀ ℚ) : φ (v + shiftR v) = 0 := by
  rw [map_add, φ_shiftR, add_neg_cancel]

end R_119.Shift

end DartLean
