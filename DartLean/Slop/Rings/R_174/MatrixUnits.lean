module

public import DartLean.Slop.Matrix.MatrixUnitRefutations
public import DartLean.Slop.Rings.R_174.Def
public import DartLean.Slop.Matrix.AbstractMatrixUnitRefutations

@[expose] public section

namespace DartLean

/-- `R_174 = RCFM_ω(ℚ)` contains every matrix unit `E_{ij} = rankOne j eᵢ`: it has one nonzero
column and one nonzero entry in each row. -/
theorem R_174_matrixUnits (i j : ℕ) (_h : i < j) :
    MatrixUnits.mu i j ∈ Set.range R_174.toEnd :=
  R_174.rankOne_mem_range j (Finsupp.single i (1 : ℚ))

/-! ### The matrix units as a system **inside the ring itself**

`R_174` is a subring of `End_ℚ(ℚ^{(ℕ)})` that contains every `E_{ij}`, so the matrix units are
elements of `R_174` on the nose — no ring hom, and no injectivity hypothesis, is needed to feed
them to `AbstractMatrixUnits`. -/

/-- The `ω × ω` matrix units, as elements of `R_174`. -/
noncomputable def R_174.matrixUnit (i j : ℕ) : R_174 :=
  ⟨MatrixUnits.mu i j,
    rankOne_mem_R_174Sub j (Finsupp.single i (1 : ℚ))⟩

theorem R_174.matrixUnit_mul (i j k l : ℕ) :
    R_174.matrixUnit i j * R_174.matrixUnit k l = if j = k then R_174.matrixUnit i l else 0 := by
  classical
  by_cases h : j = k
  · rw [ite_eq_left h]
    refine Subtype.ext ?_
    change MatrixUnits.mu i j * MatrixUnits.mu k l = MatrixUnits.mu i l
    rw [MatrixUnits.mu_mul, ite_eq_left h]
  · rw [ite_eq_right h]
    refine Subtype.ext ?_
    change MatrixUnits.mu i j * MatrixUnits.mu k l = 0
    rw [MatrixUnits.mu_mul, ite_eq_right h]

theorem R_174.matrixUnit_ne_zero (i j : ℕ) : R_174.matrixUnit i j ≠ 0 := fun h =>
  MatrixUnits.mu_ne_zero i j (congrArg Subtype.val h)

theorem R_174.upperMatrixUnits : AbstractMatrixUnits.UpperMatrixUnits R_174 R_174.matrixUnit :=
  ⟨fun i j k l _ _ => R_174.matrixUnit_mul i j k l, fun i j _ => R_174.matrixUnit_ne_zero i j⟩

end DartLean
