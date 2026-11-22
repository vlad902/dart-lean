module

public import DartLean.Slop.Fields.OrderedFieldProperties
public import DartLean.Slop.Rings.R_85.Def
public import Mathlib.NumberTheory.Padics.Hensel

@[expose] public section

open Polynomial

namespace DartLean

/-- `-7` has a square root in `ℤ_[2]`: apply Hensel's lemma to `F = X² + 7` at `a = 1`, where
`‖F(1)‖ = ‖8‖₂ = 1/8 < 1/4 = ‖2‖₂² = ‖F'(1)‖²`.  (Classically: a `2`-adic unit is a square iff it
is `≡ 1 mod 8`, and `-7 ≡ 1 mod 8`.) -/
theorem R_85_exists_mul_self_eq_neg_seven : ∃ z : ℚ_[2], z * z = -((7 : ℕ) : ℚ_[2]) := by
  have hn2 : ‖(2 : ℤ_[2])‖ = ((2 : ℕ) : ℝ)⁻¹ := by
    have h : (2 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) := by norm_num
    rw [h, PadicInt.norm_p]
  have hn8 : ‖(8 : ℤ_[2])‖ = ((2 : ℕ) : ℝ) ^ (-3 : ℤ) := by
    have h : (8 : ℤ_[2]) = ((2 : ℕ) : ℤ_[2]) ^ 3 := by push_cast; norm_num
    rw [h, PadicInt.norm_p_pow]
    norm_num
  have hnorm : ‖(aeval (1 : ℤ_[2]) (X ^ 2 + C 7 : ℤ_[2][X]))‖ <
      ‖(aeval (1 : ℤ_[2]) (derivative (X ^ 2 + C 7 : ℤ_[2][X])))‖ ^ 2 := by
    have e1 : (aeval (1 : ℤ_[2]) (X ^ 2 + C 7 : ℤ_[2][X])) = 8 := by simp; norm_num
    have e2 : (aeval (1 : ℤ_[2]) (derivative (X ^ 2 + C 7 : ℤ_[2][X]))) = 2 := by
      simp [derivative_add]
      norm_num
    rw [e1, e2, hn2, hn8]
    norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hnorm
  have hz2 : (z : ℤ_[2]) ^ 2 + 7 = 0 := by simpa using hz
  have h7 : ((7 : ℤ_[2]) : ℚ_[2]) = 7 := by
    rw [show (7 : ℤ_[2]) = ((7 : ℕ) : ℤ_[2]) by push_cast; ring, PadicInt.coe_natCast]
    push_cast
    ring
  refine ⟨(z : ℚ_[2]), ?_⟩
  have hc := congrArg (fun w : ℤ_[2] => (w : ℚ_[2])) hz2
  simp only [PadicInt.coe_add, PadicInt.coe_pow, PadicInt.coe_zero] at hc
  rw [h7] at hc
  push_cast
  linear_combination hc

/-- `ℚ_[2]` is not an ordered field: it is not formally real — `-7` is a square, so `-1 = z² + 6`
would be a sum of squares, forcing `-1 ≥ 0`. -/
@[dart_ring_property]
theorem not_P_58_R_85 : ¬ P_58 R_85 := by
  obtain ⟨z, hz⟩ := R_85_exists_mul_self_eq_neg_seven
  exact not_P_58_of_mul_self_eq_neg_natCast (R := R_85) (i := z) (n := 7) (by norm_num) hz

end DartLean
