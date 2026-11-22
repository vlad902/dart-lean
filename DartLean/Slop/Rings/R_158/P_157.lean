module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_158.KillMaps
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `RING_000158` (progression-free polynomial ring) is a UGP ring (`PROP_000157`)

Let `Ra = Rb`, say `a = s b` and `b = t a`, and let `s₀ ∈ ℚ` be the constant term of `s`.  For a
progression-free `V`, `piS V` lands in the domain `ℚ[xᵢ]`: if `piS V a ≠ 0` then
`piS V s · piS V t = 1`, so `piS V s` is the constant `s₀`; if `piS V a = 0` then also
`piS V b = 0`.  Either way `piS V a = s₀ · piS V b`, so `a = s₀ b` by joint injectivity
(`R_158.eq_of_forall_piS`).  If `s₀ ≠ 0` it is a unit; if `s₀ = 0` then `a = 0 = b`. -/

namespace R_158

/-- The image of a rational constant in `R_158`. -/
noncomputable def cst (q : ℚ) : R_158 := mk (C q)

theorem piS_cst (T : Set ℤ) (hT : ProgressionFree T) (q : ℚ) : piS T hT (cst q) = C q := by
  rw [cst, piS_mk, killOutside, aeval_C]
  rfl

end R_158

open R_158 in
/-- **`RING_000158` is a (left) UGP ring.** -/
@[dart_ring_property]
theorem P_157_left_R_158 : P_157.left R_158 := by
  intro a b hab
  have ha : a ∈ {x : R_158 | ∃ r : R_158, x = r * b} := hab ▸ ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : R_158 | ∃ r : R_158, x = r * a} := hab.symm ▸ ⟨1, (one_mul b).symm⟩
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  set s₀ : ℚ := constantCoeffQuot s with hs₀
  have key : a = cst s₀ * b := by
    refine eq_of_forall_piS fun V hV => ?_
    rw [map_mul, piS_cst]
    by_cases hz : piS V hV a = 0
    · have hbz : piS V hV b = 0 := by rw [ht, map_mul, hz, mul_zero]
      rw [hz, hbz, mul_zero]
    · have h1 : piS V hV a = (piS V hV s * piS V hV t) * piS V hV a := by
        conv_lhs => rw [hs, ht]
        rw [map_mul, map_mul, mul_assoc]
      have hunit : piS V hV s * piS V hV t = 1 := by
        have h2 : (piS V hV s * piS V hV t - 1) * piS V hV a = 0 := by
          rw [sub_mul, ← h1, one_mul, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hz)
      obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := piS V hV s)).mp
        (IsUnit.of_mul_eq_one _ hunit)
      have hr' : r = s₀ := by
        have := constantCoeff_piS V hV s
        rw [hr, constantCoeff_C] at this
        exact this
      rw [hs, map_mul, hr, hr']
  by_cases h0 : s₀ = 0
  · have ha0 : a = 0 := by
      rw [key, h0, cst, map_zero, map_zero, zero_mul]
    have hb0 : b = 0 := by rw [ht, ha0, mul_zero]
    exact ⟨1, isUnit_one, by rw [ha0, hb0, mul_zero]⟩
  · refine ⟨cst s₀, ⟨⟨cst s₀, cst s₀⁻¹, ?_, ?_⟩, rfl⟩, key⟩
    · rw [cst, cst, ← map_mul, ← map_mul, mul_inv_cancel₀ h0, map_one, map_one]
    · rw [cst, cst, ← map_mul, ← map_mul, inv_mul_cancel₀ h0, map_one, map_one]

end DartLean
