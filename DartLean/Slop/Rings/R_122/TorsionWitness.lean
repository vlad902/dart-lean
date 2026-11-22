module

public import DartLean.Slop.Modules.PruferPadic
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Totient
public import DartLean.Slop.Modules.PruferPadicModule

@[expose] public section

namespace DartLean

/-- The class of `1/2ᵏ⁺¹` in `ℚ₂/ℤ₂`. -/
noncomputable def R_122_wit (k : ℕ) : Zpinf := Zpinf.mk (((2 : ℚ_[2]) ^ (k + 1))⁻¹)

theorem R_122_wit_smul (k : ℕ) : ((2 : ℤ_[2]) ^ k) • R_122_wit k ≠ 0 := by
  rw [R_122_wit, DartLean.Zpinf.smul_mk, Ne, Zpinf.mk_eq_zero_iff]
  push_cast
  rw [(by norm_cast : (((2 : ℤ_[2]) : ℚ_[2])) = (2 : ℚ_[2]))]
  have key : (2 : ℚ_[2]) ^ k * ((2 : ℚ_[2]) ^ (k + 1))⁻¹ = ((2 : ℚ_[2]) ^ 1)⁻¹ := by
    rw [pow_succ, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (two_ne_zero : (2 : ℚ_[2]) ≠ 0)), one_mul, pow_one]
  rw [key, Zpinf.norm_inv_two_pow]
  norm_num

end DartLean
