module

public import DartLean.Slop.Matrix.MatrixUnitRefutations
public import DartLean.Slop.Rings.R_176.Def
public import DartLean.Slop.Matrix.AbstractMatrixUnitRefutations

@[expose] public section

namespace DartLean

/-- `R_176 = T_ω(ℚ)` contains the matrix units `E_{ij} = rankOne j eᵢ` **above the diagonal**,
which is all the refutations of `DartLean/Slop/Matrix/MatrixUnitRefutations.lean` use. -/
theorem R_176_matrixUnits (i j : ℕ) (h : i < j) :
    MatrixUnits.mu i j ∈ Set.range R_176.toEnd :=
  ⟨⟨MatrixUnits.mu i j, rankOne_single_mem_R_176Sub' (i := j) (j := i) h.le⟩, rfl⟩

/-! ### The upper triangle of matrix units, **inside the ring itself**

`R_176 = T_ω(ℚ)` contains `E_{ij}` exactly for `i ≤ j` — the diagonal and everything above it.
That is all `AbstractMatrixUnits` ever uses (`MulLaw` is stated on `i ≤ j`, and
`UpperMatrixUnits` on `i < j`), so the refutations apply to `R_176` **natively**: no ring hom into
`End_ℚ(ℚ^{(ℕ)})`, and no injectivity hypothesis. -/

/-- The matrix units of the upper triangle as elements of `R_176`; junk `0` strictly below the
diagonal, where `T_ω(ℚ)` has nothing. -/
noncomputable def R_176.matrixUnit (i j : ℕ) : R_176 :=
  if h : i ≤ j then ⟨MatrixUnits.mu i j, rankOne_single_mem_R_176Sub' h⟩ else 0

theorem R_176.toEnd_matrixUnit {i j : ℕ} (h : i ≤ j) :
    R_176.toEnd (R_176.matrixUnit i j) = MatrixUnits.mu i j := by
  unfold R_176.matrixUnit
  rw [dite_eq_left h]
  rfl

theorem R_176.matrixUnit_mul {i j k l : ℕ} (hij : i ≤ j) (hkl : k ≤ l) :
    R_176.matrixUnit i j * R_176.matrixUnit k l = if j = k then R_176.matrixUnit i l else 0 := by
  classical
  refine R_176.toEnd_injective ?_
  rw [map_mul, R_176.toEnd_matrixUnit hij, R_176.toEnd_matrixUnit hkl, MatrixUnits.mu_mul]
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left h, R_176.toEnd_matrixUnit (show i ≤ l by omega)]
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

theorem R_176.matrixUnit_ne_zero {i j : ℕ} (h : i ≤ j) : R_176.matrixUnit i j ≠ 0 := fun h0 =>
  MatrixUnits.mu_ne_zero i j (by rw [← R_176.toEnd_matrixUnit h, h0, map_zero])

theorem R_176.upperMatrixUnits : AbstractMatrixUnits.UpperMatrixUnits R_176 R_176.matrixUnit :=
  ⟨fun _ _ _ _ hij hkl => R_176.matrixUnit_mul hij.le hkl.le, fun _ _ h => R_176.matrixUnit_ne_zero h.le⟩

end DartLean
