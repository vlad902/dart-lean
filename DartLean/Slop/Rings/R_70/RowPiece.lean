module

public import DartLean.Slop.Rings.R_70.FinRank

@[expose] public section

namespace DartLean

/-! # Rank-one row pieces in `RING_000070`

The underlying matrix `val70` of an element of `R_70`, and the decomposition of a matrix into
its `m`-th row `rowPiece` (a rank-one element of `R_70`) plus a matrix whose rows below `m`
vanish.  These feed the socle computations of `RING_000070`. -/

open Finsupp

/-- The underlying matrix of an element of `R_70`. -/
def val70 (F : R_70) : (E_70 ℚ) := (F : ↥(R_70sub ℚ)).val

@[simp] theorem val70_mk (F : (E_70 ℚ)) (h : Toeplitz_70 F) : val70 ⟨F, h⟩ = F := rfl

theorem val70_injective : Function.Injective val70 := fun _ _ h => Subtype.ext h

/-- `RowsVanish 0` means the matrix is zero. -/
theorem eq_zero_of_rowsVanish_zero {F : (E_70 ℚ)} (h : RowsVanish 0 F) : F = 0 :=
  LinearMap.ext fun v => Finsupp.ext fun k => h v k (Nat.zero_le k)

/-- The `m`-th row of `F`, as a rank-one element of `R_70`. -/
noncomputable def rowPiece (F : (E_70 ℚ)) (m : ℕ) : R_70 :=
  ⟨LinearMap.smulRight ((FunLike.evalLinearMap ℚ (V_70 ℚ) m).comp (F : (V_70 ℚ) →ₗ[ℚ] (V_70 ℚ))) (e_70 m),
    toeplitz_70_smulRight _ _⟩

theorem rowsVanish_sub_rowPiece {F : (E_70 ℚ)} {m : ℕ} (h : RowsVanish (m + 1) F) :
    RowsVanish m (F - val70 (rowPiece F m)) := by
  intro v k hk
  change F v k - ((F v m) • e_70 m) k = 0
  rw [e_70, smul_apply, Finsupp.single_apply, smul_eq_mul]
  by_cases hkm : k = m
  · rw [ite_eq_left hkm, mul_one, ← hkm, sub_self]
  · rw [ite_eq_right hkm, mul_zero, sub_zero]
    exact h v k (by omega)

/-- `e_70 m ≠ 0`. -/
theorem e_70_ne_zero (m : ℕ) : (e_70 m : (V_70 ℚ)) ≠ 0 := fun hc =>
  one_ne_zero (α := ℚ) (by simpa [e_70] using congrArg (fun v : (V_70 ℚ) => v m) hc)

end DartLean
