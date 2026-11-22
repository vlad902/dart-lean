module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_202.Def

@[expose] public section

namespace DartLean

/-- `ℝ[x,y,z] → ℝ[x,y]`, `x ↦ x`, `y ↦ y`, `z ↦ 0`. -/
noncomputable def subst195 : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, 0]).toRingHom

/-- The embedding of the first two variables, a right inverse to `subst195`. -/
noncomputable def incl195 : Fin 2 → Fin 3 := Fin.castSucc

theorem subst195_rename_incl195 (q : MvPolynomial (Fin 2) ℝ) :
    subst195 (MvPolynomial.rename incl195 q) = q := by
  change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℝ)]
      (MvPolynomial.rename incl195 q) = q
  rw [MvPolynomial.aeval_rename]
  have h : (![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℝ)] ∘ incl195) =
      MvPolynomial.X := by
    funext i
    fin_cases i <;> rfl
  rw [h, MvPolynomial.aeval_X_left_apply]

theorem subst195_surjective : Function.Surjective subst195 :=
  fun q => ⟨MvPolynomial.rename incl195 q, subst195_rename_incl195 q⟩

/-- `subst195` sends the defining equation of the sphere to the defining equation of the circle:
`x²+y²+z²-1 ↦ x²+y²-1` (setting `z := 0`). -/
theorem subst195_f_202 : subst195 f_202 = f_91 := by
  change MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) ℝ)]
      f_202 = f_91
  rw [f_202, f_91]
  simp

theorem I_202_le_ker_comp : I_202 ≤ RingHom.ker (π_91.comp subst195) := by
  rw [I_202, Ideal.span_le]
  rintro _ rfl
  rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, subst195_f_202]
  exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span (by simp))

/-- The induced ring hom `R_202 → R_91`, `x ↦ x`, `y ↦ y`, `z ↦ 0`. -/
noncomputable def toR_91 : R_202 →+* R_91 :=
  Ideal.Quotient.lift I_202 (π_91.comp subst195)
    fun _ ha => RingHom.mem_ker.mp (I_202_le_ker_comp ha)

theorem toR_91_surjective : Function.Surjective toR_91 := by
  intro y
  obtain ⟨p, hp⟩ := π_91_surjective.comp subst195_surjective y
  exact ⟨Ideal.Quotient.mk I_202 p, hp⟩

/-- `RINGRELATION_000195`: `RING_000091` (`ℝ[x,y]/(x²+y²-1)`) `IMAGE_OF` `RING_000202`
(`ℝ[x,y,z]/(x²+y²+z²-1)`). Setting `z := 0`. -/
@[dart_ring_rel]
theorem RR_195 : ImageOf R_91 R_202 :=
  ⟨toR_91, toR_91_surjective⟩

end DartLean
