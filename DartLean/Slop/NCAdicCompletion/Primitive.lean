module

public import DartLean.Slop.Rings.R_119.Krull
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

/-! # The Toeplitz–Jacobson algebra completed at its socle

`R_119 = ℚ⟨x, y⟩ ⧸ (xy - 1)` is left primitive (`P_74_left_R_119`). The kernel of
`lhom : R_119 ↠ ℚ[t, t⁻¹] = R_175` is the socle `FM = ⊕ ℚ E i j` (`mem_FM_of_lhom_eq_zero`),
and every `p ∈ FM` satisfies `p = p q` with `q = 1 - yⁿxⁿ = E 0 0 + ⋯ + E (n-1) (n-1) ∈ ker`
for `n` large (`exists_mul_y_pow_x_pow_eq_zero`). So `ker` is idempotent, the completion of
`R_119` at it is `ℚ[t, t⁻¹]`, which is not primitive (a commutative primitive ring is a field),
refuting `MP_13` for `P_74`. -/

@[expose] public section

namespace DartLean

namespace R_119Krull

open R_119.NF R_119 LaurentPolynomial

theorem mul_y_pow_x_pow_of_le {z : R_119} {n : ℕ}
    (h : z * (R_119.y ^ n * R_119.x ^ n) = 0) {m : ℕ} (hm : n ≤ m) :
    z * (R_119.y ^ m * R_119.x ^ m) = 0 := by
  have e : R_119.y ^ m * R_119.x ^ m =
      (R_119.y ^ n * R_119.x ^ n) * (R_119.y ^ m * R_119.x ^ m) := by
    rw [mul_assoc, ← mul_assoc (R_119.x ^ n), x_pow_mul_y_pow_ge hm, ← mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hm]
  rw [e, ← mul_assoc, h, zero_mul]

/-- Every element of the socle `FM` is killed on the right by `yⁿxⁿ` for `n` large. -/
theorem exists_mul_y_pow_x_pow_eq_zero {z : R_119} (hz : z ∈ FM) :
    ∃ n, z * (R_119.y ^ n * R_119.x ^ n) = 0 := by
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hw
    refine ⟨j + 1, ?_⟩
    simp only [E, mul_assoc]
    rw [← mul_assoc (R_119.x ^ j), x_pow_mul_y_pow_ge (show j ≤ j + 1 by omega), Nat.add_sub_cancel_left,
      pow_one, ← mul_assoc e, e_mul_y, zero_mul, mul_zero]
  | zero => exact ⟨0, zero_mul _⟩
  | add a b _ _ ha hb =>
    obtain ⟨n, hn⟩ := ha
    obtain ⟨m, hm⟩ := hb
    exact ⟨max n m, by rw [add_mul, mul_y_pow_x_pow_of_le hn (le_max_left _ _),
      mul_y_pow_x_pow_of_le hm (le_max_right _ _), add_zero]⟩
  | smul r a _ ha =>
    obtain ⟨n, hn⟩ := ha
    exact ⟨n, by rw [smul_eq_mul, mul_assoc, hn, mul_zero]⟩

theorem lhom_y_pow_mul_x_pow (n : ℕ) : lhom (R_119.y ^ n * R_119.x ^ n) = 1 := by
  rw [show R_119.y ^ n * R_119.x ^ n = mon (n, n) from rfl, lhom_mon]
  simp

end R_119Krull

end DartLean
