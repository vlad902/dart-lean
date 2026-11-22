module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_169.Structure

@[expose] public section

open MvPolynomial

namespace DartLean

open R_169 in
/-- **`RING_000169` is a (left) UGP ring** (`PROP_000157`).  If `Ra = Rb`, write `a = s b`,
`b = t a`.  If `F a ≠ 0`, then `F s · F t = 1` in the domain `D`, so `F s` and hence `s` is a
unit.  If `F a = 0`, then `a, b ∈ ℚγ`, `a = κ c γ`, `b = κ d γ`, and `a = κ (c/d) · b`
(or `a = b = 0`). -/
@[dart_ring_property]
theorem P_157_left_R_169 : P_157.left R_169 := by
  intro a b hab
  have ha : a ∈ {x : R_169 | ∃ r, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : R_169 | ∃ r, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  by_cases hFa : F a = 0
  · have hFb : F b = 0 := by rw [ht, map_mul, hFa, mul_zero]
    obtain ⟨c, hc⟩ := mem_span_γ.mp ((F_eq_zero_iff a).mp hFa)
    obtain ⟨d, hd⟩ := mem_span_γ.mp ((F_eq_zero_iff b).mp hFb)
    by_cases hd0 : d = 0
    · refine ⟨1, isUnit_one, ?_⟩
      rw [hs, hd, hd0, map_zero, zero_mul, mul_zero, mul_zero]
    · refine ⟨κ (c / d), (IsUnit.mk0 _ (div_ne_zero ?_ hd0)).map κ, ?_⟩
      · rintro rfl
        rw [map_zero, zero_mul] at hc
        rw [hc, mul_zero] at ht
        exact hd0 (κ_mul_γ_eq_zero (by rw [← hd]; exact ht))
      · rw [hc, hd, ← mul_assoc, ← map_mul, div_mul_cancel₀ c hd0]
  · refine ⟨s, isUnit_of_isUnit_F ?_, hs⟩
    have h1 : F a * (F s * F t - 1) = 0 := by
      have := congrArg F hs
      rw [ht, map_mul, map_mul] at this
      rw [mul_sub, mul_one]; linear_combination -this
    exact IsUnit.of_mul_eq_one (F t) (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hFa))

end DartLean
