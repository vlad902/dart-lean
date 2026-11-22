module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_90.Def
public import DartLean.Slop.Rings.R_98.Def

@[expose] public section

namespace DartLean

namespace RR_13

/-- `ℚ[x, y] → ℚ[x_1, …, x_n]`, the inclusion as the `x_1, x_2`-variable subring
(`n > 1`, so `Fin 2 ↪ Fin n`). -/
noncomputable def ι (prm : R_98.Param) :
    MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin prm.n) ℚ :=
  MvPolynomial.rename (Fin.castLE prm.one_lt_n)

/-- `ℚ[x_1, …, x_n] → ℚ[x, y]`, sending `x_1 ↦ x`, `x_2 ↦ y`, and every other variable to `0`. -/
noncomputable def proj (prm : R_98.Param) :
    MvPolynomial (Fin prm.n) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
  MvPolynomial.aeval
    (fun i : Fin prm.n =>
      if h : (i : ℕ) < 2 then (MvPolynomial.X (⟨i, h⟩ : Fin 2) : MvPolynomial (Fin 2) ℚ) else 0)

/-- `proj` is a retraction of `ι`: both fix `x_1` and `x_2`. -/
theorem proj_comp_ι (prm : R_98.Param) :
    (proj prm).comp (ι prm) = AlgHom.id ℚ (MvPolynomial (Fin 2) ℚ) := by
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i <;> simp [ι, proj, Fin.castLE]

theorem proj_ι (prm : R_98.Param) (q : MvPolynomial (Fin 2) ℚ) : proj prm (ι prm q) = q := by
  simpa using AlgHom.congr_fun (proj_comp_ι prm) q

/-- `ℚ[x_1, …, x_n] → R_90`, projecting onto the first two variables and reducing mod
`(x², xy)`. -/
noncomputable def toR90 (prm : R_98.Param) : R_98 prm →+* R_90 :=
  show MvPolynomial (Fin prm.n) ℚ →+* R_90 from π_90.comp (proj prm).toRingHom

theorem toR90_surjective (prm : R_98.Param) : Function.Surjective (toR90 prm) := by
  intro r
  obtain ⟨q, rfl⟩ := π_90_surjective r
  refine ⟨ι prm q, ?_⟩
  change π_90 (proj prm (ι prm q)) = π_90 q
  rw [proj_ι]

end RR_13

/-- `RINGRELATION_000013`: `RING_000090` (`ℚ[x, y]/(x², xy)`) `IMAGE_OF` `RING_000098`
(`ℚ[x_1, …, x_n]`, `n > 1`). The map projects onto the first two variables (killing the rest)
and reduces modulo `(x², xy)`; it is a retraction of `ℚ[x, y] ↪ ℚ[x_1, …, x_n]` followed by
`π_90`. -/
@[dart_ring_rel]
theorem RR_13 : ∀ prm : R_98.Param, ImageOf R_90 (R_98 prm) :=
  fun prm => ⟨RR_13.toR90 prm, RR_13.toR90_surjective prm⟩

end DartLean
