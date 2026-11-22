module

public import DartLean.Slop.PowerSeries.SkewPowerSeries

/-! # Multiplying skew power series by a constant

`SkewPowerSeries.coeff_mul_C`: `(f * C a).coeff n = f.coeff n * a`, with no twist when the
constant is on the right. `SkewPowerSeries.coeff_zero_mul_X`: `f * X` has zero constant term.
-/

@[expose] public section

namespace DartLean

open Finset

namespace SkewPowerSeries

variable {A : Type*} [Ring A] {σ : A →+* A}

/-- **Right multiplication by a constant is untwisted, coefficient by coefficient.**

In `(f * C a).coeff n = ∑_{p+q=n} σ^q(f_p) · (C a)_q` only the `q = 0` slot survives, and there
`σ^0` is the identity.  (Contrast `CHom`/`C_mul_X`: multiplying by a constant on the *left* does
twist.) -/
theorem coeff_mul_C (f : SkewPowerSeries A σ) (a : A) (n : ℕ) :
    (f * C a).coeff n = f.coeff n * a := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · simp
  · rintro ⟨p, q⟩ hpq hne
    rw [Finset.mem_antidiagonal] at hpq
    rcases eq_or_ne q 0 with rfl | hq
    · exact absurd (by simp only [Prod.mk.injEq, and_true]; omega) hne
    · simp [hq]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (n, 0))).mpr (by omega)) hmem

/-- The constant coefficient of `f * x` vanishes: `x` has none. -/
theorem coeff_zero_mul_X (f : SkewPowerSeries A σ) :
    (f * (X : SkewPowerSeries A σ)).coeff 0 = 0 := by
  rw [coeff_zero_mul, coeff_X]
  simp

end SkewPowerSeries

end DartLean
