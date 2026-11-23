module

public import DartLean.Slop.Rings.R_93.Def
public import DartLean.Slop.Matrix.MatrixUnitRefutations
public import DartLean.Slop.Matrix.AbstractMatrixUnitRefutations

@[expose] public section

namespace DartLean

open MatrixUnits EndFinsupp

/-! # `RING_000093` carries all the `ω × ω` matrix units

`R_93 = ℚ·1 + S` with `S` the socle of `R_15 = End_ℚ(ℚ^{(ℕ)})`, i.e. the ideal of finite-rank
endomorphisms.  Every matrix unit `E_{ij} = mu i j` has rank `≤ 1`, hence lies in `S ⊆ R_93`.
This one membership fact feeds both the failure of a polynomial identity (`P_51`) and the failure
of Armendariz (`P_155`). -/

/-- Every matrix unit is a finite-rank endomorphism, hence lies in `R_93 = ℚ·1 + S`. -/
theorem R_93_mu_mem (i j : ℕ) : mu i j ∈ R_93Sub := by
  refine R_58S_le_R_93Sub (mem_R_58S.mpr
    ((Submodule.fg_span_singleton (Finsupp.single i (1 : ℚ))).of_le ?_))
  rintro _ ⟨x, rfl⟩
  exact Submodule.mem_span_singleton.mpr ⟨x j, rfl⟩

theorem R_93_mu_mem_range (i j : ℕ) : mu i j ∈ Set.range R_93.toEnd :=
  ⟨⟨mu i j, R_93_mu_mem i j⟩, rfl⟩

/-! ### The two matrix units `E₀₀`, `E₀₁` as elements of `R_93`

`E₀₀` is an idempotent and `0 ≠ E₀₁ ∈ E₀₀ · R_93 · (1 - E₀₀)`, which is exactly the input of
`P155.not_P_155_of_offDiag`.  Downstream this is used for `R_142 = R_93 ⊗_ℚ R_93` and for
`R_143 = [[R_142, R_142/L], [0, ℚ]]`, where the matrix units are transported along injective ring
homomorphisms. -/

/-- The matrix unit `E₀₀ ∈ R_93`. -/
noncomputable def R_93.e00 : R_93 := ⟨mu 0 0, R_93_mu_mem 0 0⟩

/-- The matrix unit `E₀₁ ∈ R_93`. -/
noncomputable def R_93.e01 : R_93 := ⟨mu 0 1, R_93_mu_mem 0 1⟩

@[simp] theorem R_93.toEnd_e00 : R_93.toEnd R_93.e00 = mu 0 0 := rfl
@[simp] theorem R_93.toEnd_e01 : R_93.toEnd R_93.e01 = mu 0 1 := rfl

theorem R_93.e00_idem : IsIdempotentElem R_93.e00 :=
  R_93.toEnd_injective (by rw [map_mul]; simp [mu_mul])

theorem R_93.e00_mul_e01 : R_93.e00 * R_93.e01 = R_93.e01 :=
  R_93.toEnd_injective (by rw [map_mul]; simp [mu_mul])

theorem R_93.e01_mul_e00 : R_93.e01 * R_93.e00 = 0 :=
  R_93.toEnd_injective (by rw [map_mul]; simp [mu_mul])

theorem R_93.e01_ne_zero : R_93.e01 ≠ 0 :=
  fun h => mu_ne_zero 0 1 (by rw [← R_93.toEnd_e01, h, map_zero])

/-! ### The matrix units as a system **inside the ring itself**

`R_93` is a subring of `End_ℚ(ℚ^{(ℕ)})` that contains every `E_{ij}`, so the matrix units are
elements of `R_93` on the nose — no ring hom, and no injectivity hypothesis, is needed to feed
them to `AbstractMatrixUnits`. -/

/-- The `ω × ω` matrix units, as elements of `R_93`. -/
noncomputable def R_93.matrixUnit (i j : ℕ) : R_93 := ⟨MatrixUnits.mu i j, R_93_mu_mem i j⟩

theorem R_93.matrixUnit_mul (i j k l : ℕ) :
    R_93.matrixUnit i j * R_93.matrixUnit k l = if j = k then R_93.matrixUnit i l else 0 := by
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

theorem R_93.matrixUnit_ne_zero (i j : ℕ) : R_93.matrixUnit i j ≠ 0 := fun h =>
  MatrixUnits.mu_ne_zero i j (congrArg Subtype.val h)

theorem R_93.upperMatrixUnits : AbstractMatrixUnits.UpperMatrixUnits R_93 R_93.matrixUnit :=
  ⟨fun i j k l _ _ => R_93.matrixUnit_mul i j k l, fun i j _ => R_93.matrixUnit_ne_zero i j⟩

end DartLean
