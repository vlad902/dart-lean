module

public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

open PowerSeries TrivSqZeroExt

universe u

namespace DartLean

variable (A : Type u) [CommRing A]

/-! # `A⟦X⟧ ⧸ (X²) ≃+* A[ε]`

The dual numbers are the quotient of the power series ring by `(X²)`.  This presents `A[ε]` as a
*hypersurface over a regular local ring* whenever `A` is a field: `k⟦X⟧` is a DVR, hence regular
local, and `[X²]` is a regular sequence in it.  That is exactly the input
`quotient_isCompleteIntersectionLocalRing_iff` (mathlib PR #46236) wants, so it is what makes
`k[x]/(x²)` a local complete intersection (`PROP_000129`).

The map is `f ↦ f₀ + f₁ ε`, which is multiplicative because `(fg)₀ = f₀g₀` and
`(fg)₁ = f₀g₁ + f₁g₀` — the very same formula as multiplication in `A[ε]`. -/

/-- The underlying function of `A⟦X⟧ →+* A[ε]`: keep the first two coefficients. -/
noncomputable def toDualNumberFun (f : A⟦X⟧) : DualNumber A :=
  inl (constantCoeff f) + inr (coeff 1 f)

@[simp] theorem fst_toDualNumberFun (f : A⟦X⟧) :
    (toDualNumberFun A f).fst = constantCoeff f := by
  simp [toDualNumberFun]

@[simp] theorem snd_toDualNumberFun (f : A⟦X⟧) :
    (toDualNumberFun A f).snd = coeff 1 f := by
  simp [toDualNumberFun]

/-- **`A⟦X⟧ →+* A[ε]`, `f ↦ f₀ + f₁ ε`.** -/
noncomputable def powerSeriesToDualNumber : A⟦X⟧ →+* DualNumber A where
  toFun := toDualNumberFun A
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' f g := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' f g := TrivSqZeroExt.ext (by simp [TrivSqZeroExt.fst_mul])
    (by simp only [TrivSqZeroExt.snd_mul, PowerSeries.coeff_one_mul, fst_toDualNumberFun,
          snd_toDualNumberFun, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
          MulOpposite.unop_op]; ring)

@[simp] theorem powerSeriesToDualNumber_apply (f : A⟦X⟧) :
    powerSeriesToDualNumber A f = inl (constantCoeff f) + inr (coeff 1 f) := rfl

theorem powerSeriesToDualNumber_surjective :
    Function.Surjective (powerSeriesToDualNumber A) := by
  intro z
  refine ⟨PowerSeries.C z.fst + PowerSeries.C z.snd * PowerSeries.X, ?_⟩
  refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- The kernel is `(X²)`. -/
theorem ker_powerSeriesToDualNumber :
    RingHom.ker (powerSeriesToDualNumber A) = Ideal.span {(PowerSeries.X : A⟦X⟧) ^ 2} := by
  ext f
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h m hm
    have h0 : (powerSeriesToDualNumber A f).fst = 0 := by rw [h]; simp
    have h1 : (powerSeriesToDualNumber A f).snd = 0 := by rw [h]; simp
    simp only [powerSeriesToDualNumber, toDualNumberFun, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
      zero_add] at h0 h1
    have hm2 : m = 0 ∨ m = 1 := by omega
    rcases hm2 with rfl | rfl
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact h0
    · exact h1
  · intro h
    have h0 : constantCoeff f = 0 := by
      have hh := h 0 (by norm_num)
      rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hh
    have h1 : coeff 1 f = 0 := h 1 (by norm_num)
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp [h0, h1]

/-- **`A⟦X⟧ ⧸ (X²) ≃+* A[ε]`.** -/
noncomputable def powerSeriesQuotXSqEquivDualNumber :
    (A⟦X⟧ ⧸ Ideal.span {(PowerSeries.X : A⟦X⟧) ^ 2}) ≃+* DualNumber A :=
  (Ideal.quotEquivOfEq (ker_powerSeriesToDualNumber A).symm).trans
    (RingHom.quotientKerEquivOfSurjective (powerSeriesToDualNumber_surjective A))

end DartLean
