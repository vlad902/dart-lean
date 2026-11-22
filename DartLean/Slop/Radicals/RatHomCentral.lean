module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Data.Int.Cast.Lemmas

@[expose] public section

/-! # Ring homomorphisms out of `ℚ` have central image

`rat_commute f q b : f q * b = b * f q` for any ring `B` and ring hom `f : ℚ →+* B`: `f q` is
`f(num) · f(den)⁻¹`, with `f(num)` an integer cast and `f(den)⁻¹` the inverse of a central unit.
This makes any such `B` a `ℚ`-algebra (`RingHom.toAlgebra'`), e.g. a skew polynomial ring over a
`ℚ`-algebra whose twist fixes `ℚ`. -/

namespace DartLean

/-- Any ring homomorphism out of `ℚ` has central image. -/
theorem rat_commute {B : Type*} [Ring B] (f : ℚ →+* B) (q : ℚ) (b : B) : f q * b = b * f q := by
  have hcomm : ∀ n : ℤ, Commute (f n) b := fun n => by rw [map_intCast]; exact Int.cast_commute n b
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have hu : IsUnit (f q.den) := ⟨⟨f q.den, f (q.den : ℚ)⁻¹, by rw [← map_mul, mul_inv_cancel₀ hd,
    map_one], by rw [← map_mul, inv_mul_cancel₀ hd, map_one]⟩, rfl⟩
  have hinv : Commute (f (q.den : ℚ)⁻¹) b := by
    have h1 : Commute (f (q.den : ℤ)) b := hcomm q.den
    have h2 : f (q.den : ℚ)⁻¹ = ↑(hu.unit⁻¹) := by
      rw [← mul_one (f _), ← hu.mul_val_inv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hd, map_one,
        one_mul]
    rw [h2]
    exact Commute.units_inv_left (by simpa using h1)
  have : q = (q.num : ℚ) * (q.den : ℚ)⁻¹ := by rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [this, map_mul]
  exact ((hcomm q.num).mul_left hinv).eq

end DartLean
