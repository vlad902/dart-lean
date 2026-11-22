module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Rings.R_6.Def
public import DartLean.Slop.Rings.R_167.Def

@[expose] public section

namespace DartLean

namespace RR_113

/-- `ℤ[x] → ℤ[x_0, x_1, …]`, the inclusion as the `x_0`-variable subring. -/
noncomputable def ι : Polynomial ℤ →ₐ[ℤ] MvPolynomial ℕ ℤ :=
  Polynomial.aeval (MvPolynomial.X 0)

/-- `ℤ[x_0, x_1, …] → ℤ[x]`, sending `x_0 ↦ x` and every other variable to `0`. -/
noncomputable def proj : MvPolynomial ℕ ℤ →ₐ[ℤ] Polynomial ℤ :=
  MvPolynomial.aeval (fun n => if n = 0 then (Polynomial.X : Polynomial ℤ) else 0)

/-- `proj` is a retraction of `ι`: both send `x_0` (resp. `x`) to `x`. -/
theorem proj_comp_ι : proj.comp ι = AlgHom.id ℤ (Polynomial ℤ) := by
  apply Polynomial.algHom_ext
  simp [ι, proj]

theorem proj_ι (p : Polynomial ℤ) : proj (ι p) = p := by
  simpa using AlgHom.congr_fun proj_comp_ι p

theorem proj_surjective : Function.Surjective proj :=
  fun p => ⟨ι p, proj_ι p⟩

end RR_113

/-- `RINGRELATION_000113`: `RING_000006` (`ℤ[x]`) `IMAGE_OF` `RING_000167`
(`ℤ[x_0, x_1, x_2, …]`). The map sends `x_0 ↦ x` and kills every other variable; it is a
retraction of the inclusion `ℤ[x] ↪ ℤ[x_0, x_1, …]`. -/
@[dart_ring_rel]
theorem RR_113 : ImageOf R_6 R_167 :=
  ⟨RR_113.proj.toRingHom, RR_113.proj_surjective⟩

end DartLean
