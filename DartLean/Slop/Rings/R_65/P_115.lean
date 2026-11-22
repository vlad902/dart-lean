module

public import DartLean.RingProperties.P_115.Def
public import DartLean.Slop.Rings.R_65.Def
public import DartLean.Slop.Rings.R_65.Dimension
public import DartLean.Slop.Rings.R_65.Properties

@[expose] public section

open Polynomial

namespace DartLean

/-! # `RING_000065` is not a regular local ring (`PROP_000115`, **lacks**)

DART's reason is *"`T = x/y` satisfies `T³ − x = 0`, which shows it is not integrally closed"* —
i.e. the cusp `ℚ[x, y]_{(x,y)}/(x² − y³)` is a one-dimensional local domain whose normalization
`ℚ[t]` is strictly bigger.

The formalization below avoids constructing the fraction field.  `R_65` is a Noetherian local
domain of Krull dimension `1`, so if it were regular local then `dimₖ 𝔪/𝔪² = 1` and it would be
a **discrete valuation ring** (`IsLocalRing.finrank_CotangentSpace_eq_one_iff`), hence a
`ValuationRing`, in which any two elements are comparable for divisibility.  But neither of
`t² , t³ ∈ R_65` divides the other: `t² · c = t³` forces `f = t·s` for the numerator/denominator
of `c`, whence `f`'s linear coefficient is `s(0) ≠ 0`, contradicting `f ∈ ℚ[t², t³]`; and
`t³ · c = t²` forces `s = t·f`, whence `s(0) = 0`, contradicting `s ∉ 𝔪`.
-/

/-- The class of `x` (equivalently `t³`) in `ℚ[t², t³]`. -/
noncomputable def z_65 : R_89 := ⟨X ^ 3, X_pow_mem_R_89 (by omega)⟩

/-- **Neither `t²` nor `t³` divides the other in `R_65`.** -/
theorem not_valuationRing_R_65 : ¬ ValuationRing R_65 := by
  intro hval
  have hinj : Function.Injective (algebraMap R_89 R_65) := ι_65_injective
  obtain ⟨c, hc⟩ := ValuationRing.cond (A := R_65)
    (algebraMap R_89 R_65 y_65) (algebraMap R_89 R_65 z_65)
  obtain ⟨⟨f, s⟩, hfs⟩ := IsLocalization.mk'_surjective (Ideal.primeCompl m_89) c
  have hspec : c * algebraMap R_89 R_65 (s : R_89) = algebraMap R_89 R_65 (f : R_89) := by
    rw [← hfs]
    exact IsLocalization.mk'_spec R_65 f s
  have hs0 : (s : R_89).val.coeff 0 ≠ 0 := fun h => s.property (mem_m_89.mpr h)
  rcases hc with h | h
  · -- `t² * c = t³`
    have h1 : algebraMap R_89 R_65 (y_65 * f) = algebraMap R_89 R_65 (z_65 * (s : R_89)) := by
      rw [map_mul, map_mul, ← hspec, ← mul_assoc, h, mul_comm]
    have h2 : y_65 * f = z_65 * (s : R_89) := hinj h1
    have h3 : (X : ℚ[X]) ^ 2 * (f : ℚ[X]) = (X : ℚ[X]) ^ 3 * ((s : R_89) : ℚ[X]) :=
      congrArg Subtype.val h2
    have h4 : (f : ℚ[X]) = (X : ℚ[X]) * ((s : R_89) : ℚ[X]) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ))) ?_
      rw [h3]; ring
    have h5 : (f : ℚ[X]).coeff 1 = 0 := f.property
    rw [h4, Polynomial.coeff_X_mul] at h5
    exact hs0 h5
  · -- `t³ * c = t²`
    have h1 : algebraMap R_89 R_65 (z_65 * f) = algebraMap R_89 R_65 (y_65 * (s : R_89)) := by
      rw [map_mul, map_mul, ← hspec, ← mul_assoc, h, mul_comm]
    have h2 : z_65 * f = y_65 * (s : R_89) := hinj h1
    have h3 : (X : ℚ[X]) ^ 3 * (f : ℚ[X]) = (X : ℚ[X]) ^ 2 * ((s : R_89) : ℚ[X]) :=
      congrArg Subtype.val h2
    have h4 : ((s : R_89) : ℚ[X]) = (X : ℚ[X]) * (f : ℚ[X]) := by
      refine mul_left_cancel₀ (pow_ne_zero 2 (Polynomial.X_ne_zero (R := ℚ))) ?_
      rw [← h3]; ring
    refine hs0 ?_
    rw [h4, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul]

/-- DART records `RING_000065 × PROP_000115` ("regular local") as **lacks**. -/
@[dart_ring_property]
theorem not_P_115_R_65 : ¬ P_115 R_65 := by
  rintro ⟨hcomm, hreg⟩
  have hreg' : IsRegularLocalRing R_65 := hreg
  have hcot : Module.finrank (IsLocalRing.ResidueField R_65)
      (IsLocalRing.CotangentSpace R_65) = 1 := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R_65).mp hreg'
    rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_65_krullDim_eq)] at h
    exact_mod_cast h
  have hdvr : IsDiscreteValuationRing R_65 :=
    IsLocalRing.finrank_CotangentSpace_eq_one_iff.mp hcot
  exact not_valuationRing_R_65
    (((IsDiscreteValuationRing.TFAE R_65 R_65_not_isField).out 1 2).mp hdvr)

end DartLean
