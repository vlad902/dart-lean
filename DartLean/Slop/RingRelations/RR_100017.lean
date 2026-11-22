module

public import DartLean.Slop.RingRelations.RR_214
public import DartLean.Slop.Rings.R_175.Def

@[expose] public section

open scoped LaurentPolynomial

namespace DartLean

namespace RR_100017Aux

/-- The ring hom `R_90 → ℚ[T;T⁻¹]`, `x ↦ 0`, `y ↦ T`. -/
noncomputable def φ : R_90 →+* LaurentPolynomial ℚ :=
  (Polynomial.toLaurent : Polynomial ℚ →+* LaurentPolynomial ℚ).comp toPoly_90

theorem toPoly_90_y : toPoly_90 RR_214.y_90 = Polynomial.X := by
  rw [RR_214.y_90, toPoly_90_π]; exact evalXZero_X_one ℚ

theorem φ_y : φ RR_214.y_90 = LaurentPolynomial.T 1 := by
  rw [φ, RingHom.comp_apply, toPoly_90_y, Polynomial.toLaurent_X]

/-- `y` kills the kernel of `toPoly_90`. -/
theorem y_mul_eq_zero {d : R_90} (h : toPoly_90 d = 0) : RR_214.y_90 * d = 0 := by
  obtain ⟨f, rfl⟩ := π_90_surjective d
  rw [toPoly_90_π] at h
  obtain ⟨g, rfl⟩ := X_zero_dvd_of_evalXZero_eq_zero h
  rw [RR_214.y_90, ← map_mul, π_90_eq_zero_iff, I_90]
  have : (MvPolynomial.X 1 * (MvPolynomial.X 0 * g) : MvPolynomial (Fin 2) ℚ) =
      g * (MvPolynomial.X 0 * MvPolynomial.X 1) := by ring
  rw [this]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

end RR_100017Aux

open RR_100017Aux in
/-- `RING_000175` (`ℚ[T, T⁻¹]`) `LOCALIZATION_OF` `RING_000090` (`ℚ[x, y]/(x², xy)`): inverting `y`
kills `x`, leaving `ℚ[y, y⁻¹]`. Not in DaRT's relation table. -/
@[dart_ring_rel]
theorem RR_100017 : LocalizationOf R_175 R_90 := by
  let _ : Algebra R_90 (LaurentPolynomial ℚ) := φ.toAlgebra
  have hloc : IsLocalization (Submonoid.powers RR_214.y_90) (LaurentPolynomial ℚ) := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨_, n, rfl⟩
      simp only [RingHom.algebraMap_toAlgebra, map_pow, φ_y]
      exact (LaurentPolynomial.isUnit_T 1).pow n
    · intro z
      obtain ⟨n, f', hf⟩ := LaurentPolynomial.exists_T_pow z
      obtain ⟨a, ha⟩ := toPoly_90_surjective f'
      refine ⟨(a, ⟨RR_214.y_90 ^ n, n, rfl⟩), ?_⟩
      change z * φ (RR_214.y_90 ^ n) = φ a
      have hT : (LaurentPolynomial.T 1 : LaurentPolynomial ℚ) ^ n = LaurentPolynomial.T n := by
        rw [LaurentPolynomial.T_pow, mul_one]
      rw [map_pow, φ_y, hT, ← hf, φ, RingHom.comp_apply, ha]
    · intro a b hab
      simp only [RingHom.algebraMap_toAlgebra, φ, RingHom.comp_apply] at hab
      have h1 : toPoly_90 a = toPoly_90 b := Polynomial.toLaurent_injective hab
      refine ⟨⟨RR_214.y_90, 1, pow_one _⟩, ?_⟩
      simp only
      rw [← sub_eq_zero, ← mul_sub]
      exact y_mul_eq_zero (by rw [map_sub, h1, sub_self])
  exact ⟨_, ⟨(IsLocalization.algEquiv (Submonoid.powers RR_214.y_90)
    (Localization (Submonoid.powers RR_214.y_90)) (LaurentPolynomial ℚ)).symm.toRingEquiv⟩⟩

end DartLean
