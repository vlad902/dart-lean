module

public import DartLean.Slop.Rings.R_74.Def

@[expose] public section

open Quaternion

namespace DartLean

/-- **The norm form is integer-valued on the Hurwitz quaternions.**  On the all-integer
coordinates this is clear; on the all-half-integer ones,
`∑ (aᵢ + 1/2)² = ∑ (aᵢ² + aᵢ) + 4·(1/4)`. -/
theorem R_74_normSq_int {x : Quaternion ℚ} (hx : IsHurwitz x) : ∃ n : ℤ, normSq x = (n : ℚ) := by
  rw [normSq_def']
  rcases hx with ⟨a, b, c, d, hr, hi, hj, hk⟩ | ⟨a, b, c, d, hr, hi, hj, hk⟩
  · exact ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, by rw [hr, hi, hj, hk]; push_cast; ring⟩
  · refine ⟨a ^ 2 + a + b ^ 2 + b + c ^ 2 + c + d ^ 2 + d + 1, ?_⟩
    rw [hr, hi, hj, hk]; push_cast; ring

/-- A left-invertible Hurwitz quaternion has norm `1`: its norm is a nonnegative integer dividing
`1` in `ℤ`. -/
theorem R_74_normSq_eq_one {x y : R_74} (h : y * x = 1) :
    normSq (x : Quaternion ℚ) = 1 := by
  obtain ⟨m, hm⟩ := R_74_normSq_int y.property
  obtain ⟨n, hn⟩ := R_74_normSq_int x.property
  have hmul : normSq ((y : Quaternion ℚ)) * normSq ((x : Quaternion ℚ)) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, h]
    simp
  rw [hm, hn] at hmul
  have hZ : m * n = 1 := by exact_mod_cast hmul
  have hnn : (0 : ℚ) ≤ (n : ℚ) := hn ▸ normSq_nonneg
  have hn0 : 0 ≤ n := by exact_mod_cast hnn
  have hn1 : n = 1 := Int.eq_one_of_dvd_one hn0 ⟨m, by rw [mul_comm]; exact hZ.symm⟩
  rw [hn, hn1]; norm_num

end DartLean
