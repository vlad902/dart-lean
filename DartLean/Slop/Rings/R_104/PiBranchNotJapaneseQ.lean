module

public import DartLean.Slop.Products.PiConductorNotJapanese
public import DartLean.Slop.Rings.R_104.PowerSeriesBranch
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DartLean

/-!
# Characteristic-zero branch products: a finite-type domain quotient of `∏ ℚ⟦X,Y⟧` that is not N-1

The power-series instance of `PiConductorNotJapanese`, used for `RING_000104 = ∏ ℚ⟦X,Y⟧`
(`R_104/Properties.lean`): `A = ℚ⟦t⟧` and `Sᵢ = ℚ⟦t^{mᵢ}, t^{mᵢ+1}⟧` (`R_104.phi`, the image of
`ℚ⟦X,Y⟧`), of multiplicity `mᵢ` (`Sᵢ ⊆ ℚ + t^{mᵢ}ℚ⟦t⟧`) and conductor exponent `cᵢ = mᵢ²`
(`t^{mᵢ²}ℚ⟦t⟧ ⊆ Sᵢ`).
-/

namespace R_104

open PowerSeries PiConductor

/-- The branch family `Sᵢ = ℚ⟦t^{mᵢ}, t^{mᵢ+1}⟧ ⊆ ℚ⟦t⟧`. -/
noncomputable def branchDatum : Datum ℚ (PowerSeries ℚ) where
  t := X
  coeff := coeff
  coeff_C_mul_t_pow a k n := coeff_C_mul_X_pow a k n
  coeff_eq_zero_of_dvd h := X_pow_dvd_iff.mp h
  S i := (phi (mlt i) (mlt_pos i)).range
  cc i := mlt i * mlt i
  t_pow_mlt_mem i := by simpa using X_pow_mul_mem_range (mlt_pos i) 1
  t_pow_cc_mul_mem i r := X_pow_mul_mem_range' (mlt_pos i) r
  t_pow_mlt_dvd_sub i _ h := X_pow_dvd_sub_C_of_mem_range (mlt_pos i) h

end R_104

end DartLean
