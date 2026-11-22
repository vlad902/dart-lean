module

public import DartLean.Slop.Products.PiUpperTriangular

/-! # Units of upper triangular matrices over a field

`UpperTri.isUnit_iff`: a matrix in `UT m K` is a unit iff all its diagonal entries are nonzero.
-/

@[expose] public section

namespace DartLean

namespace UpperTri

variable {K : Type*} [Field K] {m : ℕ}

/-- An upper triangular matrix over a field is a unit of `UT m K` iff its diagonal entries are
all nonzero. -/
theorem isUnit_iff (M : UT m K) : IsUnit M ↔ ∀ i, M.val i i ≠ 0 := by
  constructor
  · intro h i
    have := (h.map (diagHom m K))
    exact (Pi.isUnit_iff.mp this i).ne_zero
  · intro h
    have hbt : M.val.BlockTriangular id := fun i j hij => M.property i j (by simpa using hij)
    have hdet : M.val.det = ∏ i, M.val i i := Matrix.det_of_isUpperTriangular hbt
    have hu : IsUnit M.val.det := by
      rw [hdet]
      exact (Finset.prod_ne_zero_iff.mpr fun i _ => h i).isUnit
    let : Invertible M.val := Matrix.invertibleOfIsUnitDet _ hu
    have hinv : M.val⁻¹.BlockTriangular id := Matrix.blockTriangular_inv_of_blockTriangular hbt
    refine IsUnit.of_mul_eq_one (⟨M.val⁻¹, fun i j hij => hinv (by simpa using hij)⟩ : UT m K) ?_
    exact Subtype.ext (Matrix.mul_nonsing_inv _ (by simpa using hu))

end UpperTri

end DartLean
