module

public import DartLean.Slop.OreExtension.WeylRationalDerivative
public import DartLean.Slop.OreExtension.DifferentialPolynomialMap
public import DartLean.Slop.OreExtension.WeylPairLift
public import DartLean.Slop.OreExtension.WeylPairDetection
public import DartLean.Slop.Localization.OreChart

@[expose] public section

/-! # Localizing a first Weyl algebra in its multiplication generator -/

namespace DartLean.WeylK

open Polynomial

variable (K : Type*) [Field K]

noncomputable local instance : Algebra K (WeylPair.A1 K) := WeylPair.scalarAlgebra K K

/-- Rational coefficients for the differential operators on the line. -/
abbrev A1Rat := DiffPoly (rationalDerivative K)

theorem toRational_deriv (p : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) (WeylPair.dy K p) =
      rationalDerivative K (algebraMap (Polynomial K) (RatFunc K) p) :=
  (rationalDerivative_algebraMap K p).symm

/-- The polynomial differential operators embed in the rational ones. -/
noncomputable def toRational : WeylPair.A1 K →+* A1Rat K :=
  DiffPoly.mapCoefficients (d := WeylPair.dy K) (e := rationalDerivative K)
    (algebraMap (Polynomial K) (RatFunc K))
    (toRational_deriv K)

theorem aeval_variable (p : Polynomial K) :
    aeval (WeylPair.y K) p = DiffPoly.C (WeylPair.dy K) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    rfl

theorem rationalCoefficient_fraction (r : RatFunc K) :
    ∃ (s : nonZeroDivisors (Polynomial K)) (a : Polynomial K),
      algebraMap (Polynomial K) (RatFunc K) s * r = algebraMap (Polynomial K) (RatFunc K) a := by
  have hn := RatFunc.denom_ne_zero r
  have hs : algebraMap (Polynomial K) (RatFunc K) (r.denom) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (Polynomial K) (RatFunc K))).mpr hn
  refine ⟨⟨r.denom, mem_nonZeroDivisors_iff_ne_zero.mpr hn⟩, r.num, ?_⟩
  rw [mul_comm]
  exact ((div_eq_iff hs).mp (RatFunc.num_div_denom r)).symm

theorem rational_left_fraction (b : A1Rat K) :
    ∃ (s : nonZeroDivisors (Polynomial K)) (a : WeylPair.A1 K),
      toRational K (DiffPoly.C (WeylPair.dy K) s) * b = toRational K a :=
  DiffPoly.exists_left_coefficient_denominator _ _ _ (rationalCoefficient_fraction K) b

theorem toRational_isUnit (s : nonZeroDivisors (Polynomial K)) :
    IsUnit (toRational K (DiffPoly.C (WeylPair.dy K) s)) := by
  rw [toRational, DiffPoly.mapCoefficients_C]
  exact (isUnit_iff_ne_zero.mpr
    (fun he => nonZeroDivisors.coe_ne_zero s (IsFractionRing.injective (Polynomial K)
      (RatFunc K) (he.trans (map_zero _).symm)))).map _

/-- The Ore chart obtained by inverting the nonzero polynomials in the variable. -/
noncomputable def rankOneChart :
    OreChart (polynomialDenominators (K := K) (WeylPair.y K)) (A1Rat K) where
  hom := toRational K
  injective := DiffPoly.mapCoefficients_injective _ _ (IsFractionRing.injective _ _)
  isUnit s := by
    obtain ⟨p, hp, h⟩ := s.property
    change aeval (WeylPair.y K) p = (s : WeylPair.A1 K) at h
    rw [← h, aeval_variable]
    exact toRational_isUnit K ⟨p, hp⟩
  leftFraction b := by
    obtain ⟨s, a, ha⟩ := rational_left_fraction K b
    refine ⟨⟨DiffPoly.C (WeylPair.dy K) s, ⟨s, s.property, aeval_variable K s⟩⟩, a, ha⟩

/-- The same chart also admits right fractions. -/
theorem rankOneRightFractions (b : A1Rat K) :
    ∃ d : WeylPair.A1 K, IsUnit ((rankOneChart K).hom d) ∧
      ∃ a : WeylPair.A1 K, b * (rankOneChart K).hom d = (rankOneChart K).hom a := by
  have hr (r : RatFunc K) :
      ∃ (s : nonZeroDivisors (Polynomial K)) (a : Polynomial K),
        r * algebraMap (Polynomial K) (RatFunc K) s = algebraMap (Polynomial K) (RatFunc K) a := by
    simpa only [mul_comm r] using rationalCoefficient_fraction K r
  obtain ⟨s, a, ha⟩ := DiffPoly.exists_right_coefficient_denominator
    (algebraMap (Polynomial K) (RatFunc K)) (d := WeylPair.dy K)
    (toRational_deriv K) (nonZeroDivisors (Polynomial K))
    (fun s t => Commute.all (s : Polynomial K) t) hr b
  exact ⟨DiffPoly.C (WeylPair.dy K) s, toRational_isUnit K s, a, ha⟩

end DartLean.WeylK
