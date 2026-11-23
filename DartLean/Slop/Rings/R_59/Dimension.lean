module

public import DartLean.Slop.Rings.R_59.Def
public import DartLean.Slop.Rings.R_59.GlobalDim
public import DartLean.Slop.Rings.R_165.Dimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Tactic.ReduceModChar
public import DartLean.Slop.Rings.R_59.P_163

@[expose] public section

/-!
# Dimensions of Malcev's domain `R_59`

Classical Krull dimension, composition length, cardinality and global dimension.
-/

namespace DartLean

/-! ## `DIM_000001` for `RING_000059`: Malcev's domain surjects onto `ℚ⟨s, t⟩`

The monoid map `a, b, c, d ↦ 1`, `x, y ↦ s`, `u, v ↦ t` respects Malcev's relations
`ax = by`, `cx = dy`, `au = bv` (each side becomes `s` or `t`), so it induces a surjection
`ℚ[M] ↠ ℚ⟨s, t⟩ = R_165`, and `ℚ⟨s, t⟩` has infinite classical Krull dimension
(`R_165_krullDim_eq`). -/

namespace R_59

/-- The images of the eight generators `a, b, c, d, x, y, u, v` in `ℚ⟨s, t⟩`. -/
noncomputable def gen : Fin 8 → FreeAlgebra ℚ (Fin 2)
  | 0 | 1 | 2 | 3 => 1
  | 4 | 5 => FreeAlgebra.ι ℚ 0
  | 6 | 7 => FreeAlgebra.ι ℚ 1

/-- The monoid hom `M_59 → ℚ⟨s, t⟩`. -/
noncomputable def monHom : M_59 →* FreeAlgebra ℚ (Fin 2) :=
  PresentedMonoid.lift gen (by
    intro a b h
    cases h <;> simp [g59, gen])

/-- The surjection `R_59 = ℚ[M_59] ↠ ℚ⟨s, t⟩`. -/
noncomputable def proj : R_59 →+* FreeAlgebra ℚ (Fin 2) :=
  (MonoidAlgebra.lift ℚ (FreeAlgebra ℚ (Fin 2)) M_59 monHom).toRingHom

theorem proj_surjective : Function.Surjective proj := by
  have hrange : (MonoidAlgebra.lift ℚ (FreeAlgebra ℚ (Fin 2)) M_59 monHom).range = ⊤ := by
    rw [eq_top_iff, ← FreeAlgebra.adjoin_range_ι, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨MonoidAlgebra.single (m59 4) 1, by
        change MonoidAlgebra.lift ℚ (FreeAlgebra ℚ (Fin 2)) M_59 monHom
          (MonoidAlgebra.single (m59 4) 1) = _
        rw [MonoidAlgebra.lift_single, one_smul]; rfl⟩
    · exact ⟨MonoidAlgebra.single (m59 6) 1, by
        change MonoidAlgebra.lift ℚ (FreeAlgebra ℚ (Fin 2)) M_59 monHom
          (MonoidAlgebra.single (m59 6) 1) = _
        rw [MonoidAlgebra.lift_single, one_smul]; rfl⟩
  intro y
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp (hrange ▸ Algebra.mem_top : y ∈ _)
  exact ⟨x, hx⟩

end R_59

section
/-- **DART's `DIM_000004` (left) for `RING_000059`: `2`.**  Upper bound: the Bergman–Dicks
resolution `0 → R ⊗ M³ → R ⊗ M⁸ → R ⊗ M → M → 0` (`R_59.globalDimension_le_two`); lower
bound: `R_59` is left coherent but not left semihereditary, so already `w.gl.dim ≥ 2`. -/
@[dart_ring_fact]
theorem R_59_globalDimension_eq : globalDimension.{0} R_59 = 2 :=
  le_antisymm R_59.globalDimension_le_two
    (R_59.two_le_weakGlobalDim.trans (weakGlobalDim_le_globalDimension R_59))
end

section
/-- **DART's `DIM_000004` (right) for `RING_000059`: `2`** (the involution `R_59 ≃ R_59ᵐᵒᵖ`). -/
@[dart_ring_fact]
theorem R_59_globalDimension_op_eq : globalDimension.{0} R_59ᵐᵒᵖ = 2 := by
  let := R_59.Inv.starRing
  rw [← globalDimension_eq_of_ringEquiv (starRingEquiv (R := R_59)), R_59_globalDimension_eq]
end

section
/-- **DART's `DIM_000005` for `RING_000059`: `2`.** -/
@[dart_ring_fact]
theorem R_59_weakGlobalDim_eq : weakGlobalDim R_59 = 2 :=
  le_antisymm ((weakGlobalDim_le_globalDimension R_59).trans R_59.globalDimension_le_two)
    R_59.two_le_weakGlobalDim
end

section
/-- **`RING_000059` has infinite classical Krull dimension** (`DIM_000001`): it surjects onto
`ℚ⟨s, t⟩` (`R_59.proj_surjective`), whose classical Krull dimension is `∞`. -/
@[dart_ring_fact]
theorem R_59_krullDim_eq : ringClassicalKrullDim R_59 = ⊤ := by
  have h := ringClassicalKrullDim_le_of_surjective R_59.proj R_59.proj_surjective
  have h165 : ringClassicalKrullDim (FreeAlgebra ℚ (Fin 2)) = ⊤ := R_165_krullDim_eq
  rw [h165] at h
  exact top_le_iff.mp h
end

end DartLean
