module

public import DartLean.Slop.Rings.R_125.Def
public import DartLean.Slop.OreExtension.WeylPairLift
public import DartLean.Slop.OreExtension.WeylPairDetection
public import Mathlib.Algebra.Category.ModuleCat.Basic

@[expose] public section

/-! # The two denominator systems for the second Weyl algebra -/

namespace DartLean.R_125

open Polynomial

noncomputable instance : Algebra ℚ R_125 := WeylPair.scalarAlgebra R_66 ℚ

/-- The central second polynomial variable before adjoining its derivative. -/
noncomputable def x₂ : R_125 := WeylPair.y R_66

/-- The derivative in the second Weyl pair. -/
noncomputable def d₂ : R_125 := DiffPoly.X derivative

/-- The Fourier automorphism of the second Weyl pair fixing the first pair. -/
noncomputable def fourier : R_125 ≃+* R_125 := WeylPair.fourier R_66

theorem d₂_mul_x₂ : d₂ * x₂ = x₂ * d₂ + 1 := WeylPair.d_mul_y R_66

@[simp] theorem fourier_x₂ : fourier x₂ = d₂ := WeylPair.fourier_y R_66

/-- The nonzero polynomials in the second variable. -/
noncomputable def xDenominators : Submonoid R_125 := polynomialDenominators (K := ℚ) x₂

/-- The nonzero polynomials in the second derivative. -/
noncomputable def dDenominators : Submonoid R_125 := xDenominators.map fourier.toRingHom

theorem denominator_joint_detection (M : ModuleCat R_125) (v : M)
    (s : xDenominators) (t : dDenominators)
    (hs : (s : R_125) • v = 0) (ht : (t : R_125) • v = 0) : v = 0 := by
  refine weylPair_joint_detection x₂ d₂ (sub_eq_iff_eq_add'.mpr d₂_mul_x₂)
    fourier fourier_x₂ ?_ v s t hs ht
  ext c
  exact WeylPair.fourier_const R_66 (algebraMap ℚ R_66 c)

end DartLean.R_125
