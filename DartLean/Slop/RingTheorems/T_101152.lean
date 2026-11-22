module

public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_156.Def
public import DartLean.Slop.Regular.ICAndACCPRules

@[expose] public section

universe u

namespace DartLean

/-! # `T_101152` — left co-Hopfian ∧ left McCoy ⟹ internal cancellation (IC)

The mixed form left co-Hopfian ∧ right McCoy is false.

**Proof.**  This project's own (DaRT's publications were searched for McCoy together with
co-Hopfian / internal cancellation / unit-regular; none states this).  IC is equivalent to
"every regular element is unit-regular" (D. Khurana, T. Y. Lam, *Rings with internal
cancellation*, J. Algebra 284 (2005), (1.5); here `ICAndACCP.p158_of_regUReg`).  Let `x = x y₀ x`,
put `y = y₀ x y₀`, so `x y x = x`, `y x y = y`; let `e = x y`, `e' = y x`.
1. *Left McCoy, degree ≤ 1* (`eq_zero_of_mem`).  If `z e = 0` and `z e' = z` then `z = 0`: with
   `ν = z y + z t`, `γ = (1 - e) - x t` one has `ν γ = 0`, `γ ≠ 0` (unless `R = 0`), and if
   `z ≠ 0` then `ν ≠ 0`, so left McCoy gives `r ≠ 0` with `r (1 - e) = 0 = r x`, whence
   `r = r e = r x y = 0`.
2. `u = x + (1 - e)(1 - e')` has zero left annihilator: `w u = 0` gives (multiplying by `e'` and
   `1 - e'`) `w x = 0`, hence `w e = 0`, and then `w = w e'`; `eq_zero_of_mem` gives `w = 0`.
3. Left co-Hopfian makes `u` a unit, and `u e' = x`, so `x u⁻¹ x = u e' e' = x`.

Only the degree-1 instance of left McCoy is used (left *linearly* McCoy suffices).  No
`Nontrivial` hypothesis is needed.
-/

namespace CoHopfianMcCoyIC

open Polynomial

variable {R : Type u} [Ring R]

/-- In a left McCoy ring, if `x y x = x`, `y x y = y`, then
`R (1 - x y) ∩ R (y x) = 0`. -/
theorem eq_zero_of_mem (h156 : P_156.left R) {x y z : R} (hxyx : x * y * x = x)
    (hyxy : y * x * y = y) (hze : z * (x * y) = 0) (hze' : z * (y * x) = z) : z = 0 := by
  by_contra hz
  set e := x * y with he
  have hee : e * e = e := by rw [he, ← mul_assoc, hxyx]
  have hex : e * x = x := by rw [he, hxyx]
  have hye : y * e = y := by rw [he, ← mul_assoc, hyxy]
  have hzx : z * x = 0 := by rw [← hex, ← mul_assoc, hze, zero_mul]
  have hzy : z * y * (1 - e) = 0 := by
    rw [mul_sub, mul_one, ← hye, mul_assoc, mul_assoc, hee, ← mul_assoc, sub_self]
  have hzyx : z * y * x = z := by rw [mul_assoc, hze']
  have hz1e : z * (1 - e) = z := by rw [mul_sub, mul_one, hze, sub_zero]
  set ν : R[X] := C (z * y) + C z * X with hν
  set γ : R[X] := C (1 - e) - C x * X with hγ
  have hνγ : ν * γ = 0 := by
    have hXC : ∀ a : R, X * C a = C a * X := fun a => (commute_X (C a)).eq
    have hXC' : ∀ a : R, X * (C a * X) = C a * (X * X) := fun a => by
      rw [← mul_assoc, hXC, mul_assoc]
    have : ν * γ = C (z * y) * C (1 - e) + (C z * C (1 - e) - C (z * y) * C x) * X -
        C z * C x * (X * X) := by
      simp only [hν, hγ, add_mul, mul_sub, sub_mul, mul_assoc, hXC', hXC]
      abel
    simp only [← C_mul] at this
    rw [this, hzy, hzyx, hz1e, hzx, sub_self, C_0, zero_mul, zero_mul, zero_add, sub_zero]
  have hν0 : ν ≠ 0 := fun h => hz (by
    have := congrArg (fun p => p.coeff 1) h
    simpa only [hν, coeff_add, coeff_C_mul_X, coeff_C, ite_true, one_ne_zero, ite_false,
      zero_add, coeff_zero] using this)
  have hγ1 : γ.coeff 1 = -x := by simp [hγ, coeff_one]
  have hγ0 : γ.coeff 0 = 1 - e := by simp [hγ]
  have hγne : γ ≠ 0 := by
    intro h
    have hx : x = 0 := by simpa [h] using hγ1.symm
    have h1 : (1 : R) - e = 0 := by rw [← hγ0, h, coeff_zero]
    rw [he, hx, zero_mul, sub_zero] at h1
    exact hz (by rw [← mul_one z, h1, mul_zero])
  obtain ⟨r, hr0, hrγ⟩ := h156 ν γ hν0 hγne hνγ
  have h0 : r * (1 - e) = 0 := by
    simpa [coeff_C_mul, hγ0] using congrArg (fun p => p.coeff 0) hrγ
  have h1 : r * x = 0 := by
    have := congrArg (fun p => p.coeff 1) hrγ
    simp only [coeff_C_mul, hγ1, coeff_zero, mul_neg, neg_eq_zero] at this
    exact this
  apply hr0
  have : r = r * e := by rw [mul_sub, mul_one, sub_eq_zero] at h0; exact h0
  rw [this, he, ← mul_assoc, h1, zero_mul]

/-- Left co-Hopfian ∧ left McCoy ⟹ every regular element is unit-regular. -/
theorem regUReg (h83 : P_83.left R) (h156 : P_156.left R) : P158.RegUReg R := by
  rintro x ⟨y₀, hy₀⟩
  set y := y₀ * x * y₀ with hy
  have hxyx : x * y * x = x := by
    rw [hy, show x * (y₀ * x * y₀) * x = (x * y₀ * x) * y₀ * x by noncomm_ring, hy₀, hy₀]
  have hyxy : y * x * y = y := by
    rw [hy, show y₀ * x * y₀ * x * (y₀ * x * y₀) = y₀ * (x * y₀ * x * y₀ * x) * y₀ by
      noncomm_ring, hy₀, hy₀]
  set e := x * y with he
  set e' := y * x with he'
  have hxe' : x * e' = x := by rw [he', ← mul_assoc, hxyx]
  have he'e' : e' * e' = e' := by rw [he', ← mul_assoc, show y * x * y = y from hyxy]
  set u := x + (1 - e) * (1 - e') with hu
  have hue' : u * e' = x := by
    have h0 : (1 - e') * e' = 0 := by rw [sub_mul, one_mul, he'e', sub_self]
    rw [hu, add_mul, hxe', mul_assoc, h0, mul_zero, add_zero]
  have hu1 : u * (1 - e') = (1 - e) * (1 - e') := by
    rw [mul_sub, mul_one, hue', hu]
    abel
  have hunit : IsUnit u := by
    refine h83 u fun w hw => ?_
    have hwx : w * x = 0 := by rw [← hue', ← mul_assoc, hw, zero_mul]
    have hwe : w * e = 0 := by rw [he, ← mul_assoc, hwx, zero_mul]
    have hw1 : w * (1 - e') = 0 := by
      have h2 : w * (u * (1 - e')) = 0 := by rw [← mul_assoc, hw, zero_mul]
      rw [hu1, ← mul_assoc, mul_sub w 1 e, mul_one, hwe, sub_zero] at h2
      exact h2
    have hwe' : w * e' = w := by rw [mul_sub, mul_one, sub_eq_zero] at hw1; exact hw1.symm
    exact eq_zero_of_mem h156 hxyx hyxy hwe hwe'
  obtain ⟨U, hU⟩ := hunit
  refine ⟨U⁻¹, ?_⟩
  rw [← hue', ← hU, show (U : R) * e' * ↑U⁻¹ * (↑U * e') = U * e' * (↑U⁻¹ * ↑U) * e' by
    noncomm_ring, Units.inv_mul, mul_one, mul_assoc, he'e']

end CoHopfianMcCoyIC

variable {R : Type u} [Ring R]

/-- **T_101152** (DaRT sides `2:83 ∧ 2:156 ⟹ 0:158`): *a left co-Hopfian left McCoy ring has
internal cancellation.* -/
@[dart_ring_theorem]
theorem T_101152 : P_83.left R ∧ P_156.left R → P_158 R := fun ⟨h83, h156⟩ =>
  ICAndACCP.p158_of_regUReg (CoHopfianMcCoyIC.regUReg h83 h156)

/-- The mirror of **T_101152**: *a right co-Hopfian right McCoy ring has internal cancellation.* -/
theorem T_101152_right : P_83.right R ∧ P_156.right R → P_158 R := fun ⟨h83, h156⟩ =>
  (SymmetricRingProperty.symmetric_iff' R P_158).mpr (T_101152 (R := Rᵐᵒᵖ) ⟨h83, h156⟩)

end DartLean
