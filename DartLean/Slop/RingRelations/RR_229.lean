module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.Rings.R_23.Def
public import DartLean.Slop.Rings.R_216.Basic

@[expose] public section

/-! # `RINGRELATION_000229`: `RING_000023` `IMAGE_OF` `RING_000216`

`𝔽₂[W, X, Y, Z]/(W, X, Y, Z)² ↠ 𝔽₂[x, y]/(x, y)²`, `W ↦ x`, `X ↦ y`, `Y, Z ↦ 0`. -/

open MvPolynomial

namespace DartLean

namespace RR_229

/-- `𝔽₂[W, X, Y, Z] → R_23`, `W ↦ x`, `X ↦ y`, `Y, Z ↦ 0`. -/
noncomputable def φ : MvPolynomial (Fin 4) (ZMod 2) →+* R_23 :=
  eval₂Hom (π_23.comp C) ![π_23 (X 0), π_23 (X 1), 0, 0]

theorem ev_23_φ (f : MvPolynomial (Fin 4) (ZMod 2)) : ev_23 (φ f) = eval 0 f := by
  change (ev_23.comp φ) f = (eval (0 : Fin 4 → ZMod 2)) f
  congr 1
  refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun i ↦ ?_)
  · simp [φ]
  · fin_cases i <;> simp [φ]

theorem φ_sq_eq_zero {f : MvPolynomial (Fin 4) (ZMod 2)}
    (hf : f ∈ MvPolynomialSqZero.irr (Fin 4) (ZMod 2) ^ 2) : φ f = 0 := by
  have hJ : ∀ g ∈ MvPolynomialSqZero.irr (Fin 4) (ZMod 2), ev_23 (φ g) = 0 := fun g hg ↦ by
    rw [ev_23_φ]
    exact RingHom.mem_ker.mp (MvPolynomialSqZero.irr_le_ker hg)
  rw [pow_two] at hf
  refine Submodule.mul_induction_on hf (fun a ha b hb ↦ ?_) (fun a b ha hb ↦ ?_)
  · rw [map_mul]
    exact mul_eq_zero_of_ev_eq_zero (hJ a ha) (hJ b hb)
  · rw [map_add, ha, hb, add_zero]

/-- The surjection `R_216 ↠ R_23`. -/
noncomputable def toR_23 : R_216 →+* R_23 :=
  Ideal.Quotient.lift _ φ fun _ hf ↦ φ_sq_eq_zero hf

theorem toR_23_surjective : Function.Surjective toR_23 := by
  intro z
  obtain ⟨a, b, c, rfl⟩ := R_23_exists_repr z
  refine ⟨Ideal.Quotient.mk _ (C a + C b * X 0 + C c * X 1), ?_⟩
  change φ (C a + C b * X 0 + C c * X 1) = _
  simp [φ]

end RR_229

/-- `RINGRELATION_000229`: `RING_000023` (`𝔽₂[x, y]/(x, y)²`) `IMAGE_OF` `RING_000216`
(`𝔽₂[W, X, Y, Z]/(W, X, Y, Z)²`), via `W ↦ x`, `X ↦ y`, `Y, Z ↦ 0`. -/
@[dart_ring_rel]
theorem RR_229 : ImageOf R_23 R_216 := ⟨RR_229.toR_23, RR_229.toR_23_surjective⟩

end DartLean
