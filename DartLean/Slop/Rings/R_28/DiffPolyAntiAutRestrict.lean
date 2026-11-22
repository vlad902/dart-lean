module

public import DartLean.Slop.Rings.R_108.Properties

@[expose] public section

namespace DartLean

universe u

/-! # An anti-automorphism of `k[x; d]`, `k` a division-like domain, restricts to `k`

If `k` has no zero divisors and every nonzero element of `k` is a unit, the units of `k[x; d]`
are the nonzero constants (degree argument, `DiffPoly.eq_zero_of_isUnit`), so any anti-isomorphism
`k[x; d] ≃+* k[x; d]ᵐᵒᵖ` maps the constants to the constants and induces an anti-automorphism of
`k` (given unbundled). -/

namespace DiffPoly

variable {k : Type u} [Ring k] [NoZeroDivisors k] [Nontrivial k] {d : RingDerivation k}

theorem exists_antiAut_coeff (hunit : ∀ a : k, a ≠ 0 → IsUnit a)
    (φ : DiffPoly d ≃+* (DiffPoly d)ᵐᵒᵖ) :
    ∃ χ : k → k, (∀ a b, χ (a + b) = χ a + χ b) ∧ (∀ a b, χ (a * b) = χ b * χ a) ∧ χ 1 = 1 := by
  let ψ : DiffPoly d → DiffPoly d := fun r => (φ r).unop
  have hC : ∀ a, ψ (C d a) = C d (coeff d (ψ (C d a)) 0) := by
    intro a
    by_cases ha : a = 0
    · subst ha
      simp only [ψ, map_zero, MulOpposite.unop_zero]
      rw [coeff_zero_eq, map_zero]
    have hu : IsUnit (ψ (C d a)) := (((hunit a ha).map (C d)).map φ).unop
    obtain ⟨N, hN, hN0⟩ := exists_degLe_coeff_ne_zero hu.ne_zero
    obtain rfl := eq_zero_of_isUnit hu hN hN0
    exact eq_C_of_degLe_zero hN
  refine ⟨fun a => coeff d (ψ (C d a)) 0, fun a b => ?_, fun a b => ?_, ?_⟩
  · apply C_injective d
    rw [map_add, ← hC, ← hC, ← hC]
    simp only [ψ, map_add, MulOpposite.unop_add]
  · apply C_injective d
    rw [map_mul, ← hC, ← hC, ← hC]
    simp only [ψ, map_mul, MulOpposite.unop_mul]
  · apply C_injective d
    rw [← hC, map_one]
    simp only [ψ, map_one, MulOpposite.unop_one]

end DiffPoly

end DartLean
