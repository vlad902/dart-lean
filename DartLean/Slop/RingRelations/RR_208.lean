module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_175.Def
public import DartLean.Slop.Rings.R_207.Def

@[expose] public section

namespace DartLean

open scoped LaurentPolynomial

/-- `ℚ[x,y] → ℚ[T,T⁻¹]`, `x ↦ T`, `y ↦ T⁻¹`. -/
noncomputable def toLaurent208 : MvPolynomial (Fin 2) ℚ →+* LaurentPolynomial ℚ :=
  (MvPolynomial.aeval ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]).toRingHom

theorem toLaurent208_surjective : Function.Surjective toLaurent208 := by
  intro f
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨a, rfl⟩ := hp
      obtain ⟨b, rfl⟩ := hq
      exact ⟨a + b, map_add _ _ _⟩
  | C_mul_T n a =>
      rcases le_or_gt 0 n with hn | hn
      · refine ⟨MvPolynomial.C a * MvPolynomial.X 0 ^ n.toNat, ?_⟩
        change MvPolynomial.aeval ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]
            (MvPolynomial.C a * MvPolynomial.X 0 ^ n.toNat) = LaurentPolynomial.C a * LaurentPolynomial.T n
        rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        simp only [Matrix.cons_val_zero]
        rw [LaurentPolynomial.T_pow, LaurentPolynomial.C_eq_algebraMap]
        congr 2
        omega
      · refine ⟨MvPolynomial.C a * MvPolynomial.X 1 ^ (-n).toNat, ?_⟩
        change MvPolynomial.aeval ![LaurentPolynomial.T 1, LaurentPolynomial.T (-1)]
            (MvPolynomial.C a * MvPolynomial.X 1 ^ (-n).toNat) = LaurentPolynomial.C a * LaurentPolynomial.T n
        rw [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [LaurentPolynomial.T_pow, LaurentPolynomial.C_eq_algebraMap]
        congr 2
        omega

/-- `RINGRELATION_000208`: `RING_000175` (`ℚ[x,x⁻¹]`, Laurent polynomials) `IMAGE_OF` `RING_000207`
(`ℚ[x,y]`). `x ↦ T`, `y ↦ T⁻¹`. -/
@[dart_ring_rel]
theorem RR_208 : ImageOf R_175 R_207 :=
  ⟨toLaurent208, toLaurent208_surjective⟩

end DartLean
