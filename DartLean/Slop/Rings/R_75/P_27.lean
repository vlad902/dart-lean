module

public import DartLean.Slop.Regular.StableRangeRefutations
public import DartLean.Slop.Rings.R_75.Def
public import Mathlib.Tactic.LinearCombination

@[expose] public section

open Quaternion

namespace DartLean

/-! # `RING_000075` (the Lipschitz quaternions `ℍ[ℤ]`) does not have stable range 1

DART's witness, verbatim: "set `x = 1013 i`, `a = 2 i`, `b = 2025`; then for nonzero `y` the
element `a + y b` can't have norm 1".  The normalization used by `PROP_000027` is `x * a + b = 1`,
which forces `b = 1 - (1013 i)(2 i) = 1 + 2026 = 2027` (DART's `2025` is off by two; nothing else
changes).

A quaternion of `ℍ[ℤ]` is a unit exactly when its norm form is `1`
(`R_75_isUnit_iff_normSq`).  Writing `y = (r, i, j, k)`, the norm of `2i + 2027 y` is
`(2027 r)² + (2 + 2027 i)² + (2027 j)² + (2027 k)² = 2027 · (2027 r² + 4 i + 2027 i² + 2027 j²
+ 2027 k²) + 4`, so setting it to `1` would make `2027` divide `3`. -/

/-- `a = 2i`. -/
def R_75_a : Quaternion ℤ := 2 * R_75_qI
/-- `b = 2027 = 1 - (1013 i)(2 i)`. -/
def R_75_b : Quaternion ℤ := 2027
/-- `x = 1013 i`. -/
def R_75_x : Quaternion ℤ := 1013 * R_75_qI

theorem R_75_qI_mul_qI : R_75_qI * R_75_qI = -1 := rfl

theorem R_75_a_re : R_75_a.re = 0 := rfl
theorem R_75_a_imI : R_75_a.imI = 2 := rfl
theorem R_75_a_imJ : R_75_a.imJ = 0 := rfl
theorem R_75_a_imK : R_75_a.imK = 0 := rfl
theorem R_75_b_re : R_75_b.re = 2027 := rfl
theorem R_75_b_imI : R_75_b.imI = 0 := rfl
theorem R_75_b_imJ : R_75_b.imJ = 0 := rfl
theorem R_75_b_imK : R_75_b.imK = 0 := rfl

theorem R_75_witness_eq : R_75_x * R_75_a + R_75_b = 1 := by
  rw [R_75_x, R_75_a]
  calc (1013 * R_75_qI) * (2 * R_75_qI) + R_75_b
      = 2026 * (R_75_qI * R_75_qI) + R_75_b := by noncomm_ring
    _ = 1 := by rw [R_75_qI_mul_qI, R_75_b]; norm_num

/-- `PROP_000027` (stable range 1) fails for `RING_000075`. -/
@[dart_ring_property]
theorem not_P_27_R_75 : ¬ P_27 R_75 := by
  have key : ∀ y : Quaternion ℤ, ¬ IsUnit (R_75_a + y * R_75_b) := by
    intro y hy
    have hn := (R_75_isUnit_iff_normSq _).mp hy
    rw [normSq_def'] at hn
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      R_75_a_re, R_75_a_imI, R_75_a_imJ, R_75_a_imK,
      R_75_b_re, R_75_b_imI, R_75_b_imJ, R_75_b_imK] at hn
    have h3 : (3 : ℤ) = 2027 * (-(2027 * y.re ^ 2 + 4 * y.imI + 2027 * y.imI ^ 2
        + 2027 * y.imJ ^ 2 + 2027 * y.imK ^ 2)) := by linear_combination hn
    have hdvd : (2027 : ℤ) ∣ 3 := ⟨_, h3⟩
    norm_num at hdvd
  exact StableRangeRefute.not_isStableRange1_of_witness (R := R_75)
    R_75_a R_75_b R_75_x R_75_witness_eq key

end DartLean
