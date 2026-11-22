module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_91.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

namespace DartLean

namespace RR_91

/-- `ℝ[x, y] → ℝ[x_0, x_1, x_2, …]`, the inclusion as the `x_0, x_1`-variable subring. -/
noncomputable def ι : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ :=
  MvPolynomial.rename Fin.val

/-- `ℝ[x_0, x_1, …] → ℝ[x, y]`, sending `x_0 ↦ x`, `x_1 ↦ y`, and every other variable to `0`. -/
noncomputable def proj : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval
    (fun n => match n with
      | 0 => (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℝ)
      | 1 => MvPolynomial.X 1
      | _ => 0)

/-- `proj` is a retraction of `ι`: both fix `x_0` and `x_1`. -/
theorem proj_comp_ι : proj.comp ι = AlgHom.id ℝ (MvPolynomial (Fin 2) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ι, proj]

theorem proj_ι (q : MvPolynomial (Fin 2) ℝ) : proj (ι q) = q := by
  simpa using AlgHom.congr_fun proj_comp_ι q

/-- `ℝ[x_0, x_1, …] → R_91`, projecting onto the first two variables and reducing mod
`(x² + y² − 1)`. -/
noncomputable def toR91 : MvPolynomial ℕ ℝ →+* R_91 := π_91.comp proj.toRingHom

theorem toR91_surjective : Function.Surjective toR91 := by
  intro r
  obtain ⟨q, rfl⟩ := π_91_surjective r
  exact ⟨ι q, by simp [toR91, proj_ι]⟩

end RR_91

/-- `RINGRELATION_000091`: `RING_000091` (`ℝ[x, y]/(x² + y² − 1)`) `IMAGE_OF` `RING_000088`
(`ℝ[x_1, x_2, x_3, …]`). The map projects onto the first two variables (killing the rest) and
reduces modulo `x² + y² − 1`; it is a retraction of the inclusion `ℝ[x, y] ↪ ℝ[x_1, x_2, …]`
followed by `π_91`. -/
@[dart_ring_rel]
theorem RR_91 : ImageOf R_91 R_88 :=
  ⟨RR_91.toR91, RR_91.toR91_surjective⟩

end DartLean
