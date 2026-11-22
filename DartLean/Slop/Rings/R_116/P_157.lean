module

public import DartLean.Slop.RingProperties.P_157.Def
public import DartLean.Slop.Rings.R_116.Def
public import Mathlib.Algebra.MvPolynomial.Nilpotent

@[expose] public section

/-! # `RING_000116` has `PROP_000157` (unique generator property)

`ℚ[x,y,z]/(xz,yz)` embeds in the product of the two domains `ℚ[x,y,z]/(z)` and `ℚ[x,y,z]/(x,y)`
(`toPlane_116`, `toLine_116`).  If `Ra = Rb`, with `a = s b` and `b = t a`, then on each component
where `a` is nonzero the image of `s` is a unit of a polynomial ring over `ℚ`, hence the constant
`s(0)` (both substitutions preserve the value at the origin).  So `a = s(0) · b` with the same
nonzero rational `s(0)` on both components. -/

open MvPolynomial

namespace DartLean

/-- In `ℚ[x,y,z]`, `x = S y`, `y = T x`, `x ≠ 0` force `S` to be the constant `S(0)`. -/
theorem R_116_eq_C_of_assoc {x y S T : MvPolynomial (Fin 3) ℚ} (hS : x = S * y) (hT : y = T * x)
    (hx : x ≠ 0) : S = C (MvPolynomial.eval 0 S) := by
  have hST : S * T = 1 := by
    have h : (S * T) * x = 1 * x := by rw [mul_assoc, ← hT, ← hS, one_mul]
    exact mul_right_cancel₀ hx h
  obtain ⟨r, -, hr⟩ := (isUnit_iff_eq_C_of_isReduced (P := S)).mp (IsUnit.of_mul_eq_one _ hST)
  rw [hr, eval_C]

theorem R_116_eval_toPlane (a : R_116) : MvPolynomial.eval 0 (toPlane_116 a) = ev0_116 a := by
  obtain ⟨f, rfl⟩ := π_116_surjective a
  rw [toPlane_116_π, ev0_116_π, eval_zero_σ_116]

theorem R_116_eval_toLine (a : R_116) : MvPolynomial.eval 0 (toLine_116 a) = ev0_116 a := by
  obtain ⟨f, rfl⟩ := π_116_surjective a
  rw [toLine_116_π, ev0_116_π, eval_zero_τ_116]

@[dart_ring_property]
theorem P_157_left_R_116 : P_157.left R_116 := by
  intro a b hab
  have ha : a ∈ {x : R_116 | ∃ r : R_116, x = r * b} := by rw [← hab]; exact ⟨1, (one_mul a).symm⟩
  have hb : b ∈ {x : R_116 | ∃ r : R_116, x = r * a} := by rw [hab]; exact ⟨1, (one_mul b).symm⟩
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  by_cases ha0 : a = 0
  · refine ⟨1, isUnit_one, ?_⟩
    rw [ht, ha0, mul_zero, mul_zero]
  set c : ℚ := ev0_116 s with hc
  -- on each component where `a` is nonzero, `s` is the constant `c`
  have key : ∀ (φ : R_116 →+* MvPolynomial (Fin 3) ℚ),
      (∀ x, MvPolynomial.eval 0 (φ x) = ev0_116 x) → φ (π_116 (C c)) = C c →
      φ a ≠ 0 → φ s = C c := by
    intro φ hφ _ hφa
    have := R_116_eq_C_of_assoc (congrArg φ hs ▸ map_mul φ s b)
      (congrArg φ ht ▸ map_mul φ t a) hφa
    rw [this, hφ, ← hc]
  have hPc : toPlane_116 (π_116 (C c)) = C c := by rw [toPlane_116_π, σ_116, aeval_C]; rfl
  have hLc : toLine_116 (π_116 (C c)) = C c := by rw [toLine_116_π, τ_116, aeval_C]; rfl
  -- the same relation `φ a = C c * φ b` on each component
  have comp : ∀ (φ : R_116 →+* MvPolynomial (Fin 3) ℚ),
      (∀ x, MvPolynomial.eval 0 (φ x) = ev0_116 x) → φ (π_116 (C c)) = C c →
      φ (a - π_116 (C c) * b) = 0 := by
    intro φ hφ hφc
    rw [map_sub, map_mul, hφc]
    by_cases hφa : φ a = 0
    · have hφb : φ b = 0 := by rw [ht, map_mul, hφa, mul_zero]
      rw [hφa, hφb, mul_zero, sub_zero]
    · rw [← key φ hφ hφc hφa, ← map_mul, ← hs, sub_self]
  have hc0 : c ≠ 0 := by
    intro hc0
    apply ha0
    have hPz : toPlane_116 a = 0 := by
      by_contra hne
      have h1 := key toPlane_116 R_116_eval_toPlane hPc hne
      rw [hc0, C_0] at h1
      rw [hs, map_mul, h1, zero_mul] at hne
      exact hne rfl
    have hLz : toLine_116 a = 0 := by
      by_contra hne
      have h1 := key toLine_116 R_116_eval_toLine hLc hne
      rw [hc0, C_0] at h1
      rw [hs, map_mul, h1, zero_mul] at hne
      exact hne rfl
    exact eq_zero_of_toPlane_toLine hPz hLz
  refine ⟨π_116 (C c), ?_, ?_⟩
  · refine IsUnit.of_mul_eq_one (π_116 (C c⁻¹)) ?_
    rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one]
  · exact sub_eq_zero.mp (eq_zero_of_toPlane_toLine (comp _ R_116_eval_toPlane hPc)
      (comp _ R_116_eval_toLine hLc))

@[dart_ring_property]
theorem P_157_right_R_116 : P_157.right R_116 :=
  RingProperty.right_of_isMulCommutative ⟨⟨mul_comm⟩⟩ P_157_left_R_116

end DartLean
