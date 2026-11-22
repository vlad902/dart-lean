module

public import DartLean.Slop.Products.PiConductorNotJapanese

@[expose] public section

namespace DartLean

/-!
# Characteristic-zero cusp products: a finite-type domain quotient that is not N-1

The polynomial instance of `PiConductorNotJapanese`, used for `RING_000208` (`R_208/P_139.lean`):
`A = ℚ[X]` and `Sᵢ = ℚ + X^{mᵢ}·ℚ[X]` (the cusp `ℚ[X^{mᵢ}, …, X^{2mᵢ-1}]`,
`CuspSubalgebra.lean`), with multiplicity and conductor exponent both `mᵢ`.  It is the
characteristic-zero version of `DartLean/Slop/Rings/R_100104/Def.lean` (the `MP_6` refutation for
`PROP_000139` over `𝔽₂`), with linear algebra over `ℚ` replacing the pigeonhole.
-/

namespace R_208

open Polynomial PiConductor

/-- The cusp family `Sᵢ = ℚ + X^{mᵢ}·ℚ[X] ⊆ ℚ[X]`. -/
noncomputable def cuspDatum : Datum ℚ ℚ[X] where
  t := X
  coeff := lcoeff ℚ
  coeff_C_mul_t_pow a k n := coeff_C_mul_X_pow a k n
  coeff_eq_zero_of_dvd h := X_pow_dvd_iff.mp h
  S i := Cusp.cusp ℚ (mlt i)
  cc := mlt
  t_pow_mlt_mem i := Cusp.X_pow_mem_cusp ℚ (mlt_pos i) le_rfl
  t_pow_cc_mul_mem i r := Cusp.X_pow_mul_mem_cusp ℚ (mlt_pos i) r
  t_pow_mlt_dvd_sub _ _ h := Cusp.sub_C_dvd_of_mem_cusp ℚ h

end R_208

end DartLean
