module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_50.Def
public import DartLean.Slop.Rings.R_88.Def

@[expose] public section

namespace DartLean

namespace RR_100

/-- `ℝ[x, y, z] → ℝ[x_0, x_1, x_2, …]`, the inclusion as the `x_0, x_1, x_2`-variable
subring. -/
noncomputable def ι : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial ℕ ℝ :=
  MvPolynomial.rename Fin.val

/-- `ℝ[x_0, x_1, …] → ℝ[x, y, z]`, sending `x_0 ↦ x`, `x_1 ↦ y`, `x_2 ↦ z`, and every other
variable to `0`. -/
noncomputable def proj : MvPolynomial ℕ ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval
    (fun n => match n with
      | 0 => (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ)
      | 1 => MvPolynomial.X 1
      | 2 => MvPolynomial.X 2
      | _ => 0)

/-- `proj` is a retraction of `ι`: both fix `x_0`, `x_1`, `x_2`. -/
theorem proj_comp_ι : proj.comp ι = AlgHom.id ℝ (MvPolynomial (Fin 3) ℝ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ι, proj]

theorem proj_ι (q : MvPolynomial (Fin 3) ℝ) : proj (ι q) = q := by
  simpa using AlgHom.congr_fun proj_comp_ι q

/-- `ℝ[x_0, x_1, …] → R_50`, projecting onto the first three variables and reducing mod
`(x², y², xz, yz, z² − xy)`. -/
noncomputable def toR50 : MvPolynomial ℕ ℝ →+* R_50 := π_50.comp proj.toRingHom

theorem toR50_surjective : Function.Surjective toR50 := by
  intro r
  obtain ⟨q, rfl⟩ := π_50_surjective r
  exact ⟨ι q, by simp [toR50, proj_ι]⟩

end RR_100

/-- `RINGRELATION_000100`: `RING_000050` (`ℝ[x, y, z]/(x², y², xz, yz, z² − xy)`) `IMAGE_OF`
`RING_000088` (`ℝ[x_1, x_2, x_3, …]`). The map projects onto the first three variables (killing
the rest) and reduces modulo the defining ideal; it is a retraction of
`ℝ[x, y, z] ↪ ℝ[x_1, x_2, …]` followed by `π_50`. -/
@[dart_ring_rel]
theorem RR_100 : ImageOf R_50 R_88 :=
  ⟨RR_100.toR50, RR_100.toR50_surjective⟩

end DartLean
