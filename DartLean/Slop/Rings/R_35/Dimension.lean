module

public import DartLean.Slop.Rings.R_35.Def
public import DartLean.Slop.Rings.R_7.Dimension
public import DartLean.Slop.Rings.R_165.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.CompositionLengthOp
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset

@[expose] public section

namespace DartLean

open Polynomial

/-- A `ℚ`-algebra map `R_35 → ℚ[X]` sending Shepherdson's matrices to the mutually inverse
unitriangular pair `A = [[1, X], [0, 1]]`, `B = [[1, -X], [0, 1]]`. -/
noncomputable def R_35_toPoly : R_35 →ₐ[ℚ] Polynomial ℚ :=
  R_35.eval ![1, X, 0, 1, 1, -X, 0, 1] (by simp) (by simp) (by simp) (by simp)

theorem R_35_toPoly_surjective : Function.Surjective R_35_toPoly := by
  have hX : (X : Polynomial ℚ) ∈ R_35_toPoly.range :=
    ⟨R_35.mk (R_35Free.g 1), by simp [R_35_toPoly]⟩
  have htop : (⊤ : Subalgebra ℚ (Polynomial ℚ)) ≤ R_35_toPoly.range := by
    rw [← Polynomial.adjoin_X]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hX)
  intro p
  exact htop (by trivial)

open Cardinal

/-- **DART's recorded cardinality `ℵ₀` for `RING_000035`.** -/
@[dart_ring_fact]
theorem R_35_card_eq : Cardinal.mk R_35 = Cardinal.aleph0 := Cardinal.mk_eq_aleph0 _

/-- DART's `DIM_000002` (composition length) for `RING_000035` (Shepherdson's domain that is not
stably finite): `∞`.  `R_35` surjects onto `ℚ[X]` (send the two matrices to the unitriangular
pair `[[1, X], [0, 1]]`, `[[1, -X], [0, 1]]`), and `ℚ[X]` has infinite composition length. -/
@[dart_ring_fact]
theorem R_35_length_eq : Module.length R_35 R_35 = ⊤ :=
  length_self_eq_top_of_surjective (R := R_35) (S := Polynomial ℚ)
    (R_35_toPoly : R_35 →+* Polynomial ℚ) R_35_toPoly_surjective R_7_length_eq

/-- DART's `DIM_000002` (composition length) for `RING_000035`, **right** value: `∞`.
The opposite of the surjection `R_35 ↠ ℚ[X]` is a surjection `R_35ᵐᵒᵖ ↠ ℚ[X]ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_35_length_op_eq : Module.length R_35ᵐᵒᵖ R_35ᵐᵒᵖ = ⊤ :=
  length_op_eq_top_of_surjective (R := R_35) (S := Polynomial ℚ)
    (R_35_toPoly : R_35 →+* Polynomial ℚ) R_35_toPoly_surjective R_7_length_op_eq

namespace R_35

/-- The generator `a` of `ℚ⟨a, b⟩`. -/
noncomputable abbrev fa : FreeAlgebra ℚ (Fin 2) := FreeAlgebra.ι ℚ 0

/-- The generator `b` of `ℚ⟨a, b⟩`. -/
noncomputable abbrev fb : FreeAlgebra ℚ (Fin 2) := FreeAlgebra.ι ℚ 1

/-- The images of `A = [[1 + ab, a], [b, 1]]` and `B = A⁻¹ = [[1, -a], [-b, 1 + ba]]` in
`ℚ⟨a, b⟩`. -/
noncomputable def freeVals : Fin 8 → FreeAlgebra ℚ (Fin 2) :=
  ![1 + fa * fb, fa, fb, 1, 1, -fa, -fb, 1 + fb * fa]

/-- `R_35 ↠ ℚ⟨a, b⟩`, `A ↦ [[1 + ab, a], [b, 1]]`. -/
noncomputable def toFree : R_35 →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  eval freeVals
    (by change (1 + fa * fb) * 1 + fa * -fb = 1; noncomm_ring)
    (by change (1 + fa * fb) * -fa + fa * (1 + fb * fa) = 0; noncomm_ring)
    (by change fb * 1 + 1 * -fb = 0; noncomm_ring)
    (by change fb * -fa + 1 * (1 + fb * fa) = 1; noncomm_ring)

theorem toFree_surjective : Function.Surjective toFree := by
  rw [← AlgHom.range_eq_top, eq_top_iff, ← FreeAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨mk (R_35Free.g 1), by
      change toFree (mk (R_35Free.g 1)) = _; rw [toFree, eval_g]; rfl⟩
  · exact ⟨mk (R_35Free.g 2), by
      change toFree (mk (R_35Free.g 2)) = _; rw [toFree, eval_g]; rfl⟩

end R_35

/-- **`DIM_000001` for `RING_000035`: infinite classical Krull dimension.**  `R_35` maps onto
`ℚ⟨a, b⟩` (`A ↦ [[1 + ab, a], [b, 1]]`, `B ↦ A⁻¹ = [[1, -a], [-b, 1 + ba]]`), and
`dim ℚ⟨a, b⟩ = ∞` (`R_165_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_35_krullDim_eq : ringClassicalKrullDim R_35 = ⊤ := by
  have h := ringClassicalKrullDim_le_of_surjective (R_35.toFree : R_35 →+* FreeAlgebra ℚ (Fin 2))
    R_35.toFree_surjective
  have h165 : ringClassicalKrullDim (FreeAlgebra ℚ (Fin 2)) = ⊤ := R_165_krullDim_eq
  rw [h165] at h
  exact top_le_iff.mp h

@[dart_ring_fact]
theorem R_35_krullDim_op_eq : ringClassicalKrullDim R_35ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]
  exact R_35_krullDim_eq

end DartLean
