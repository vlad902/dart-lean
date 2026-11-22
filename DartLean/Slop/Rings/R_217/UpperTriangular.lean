module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Rings.R_217.Def

@[expose] public section

namespace DartLean

/-! # `R_217` really is `T_2(𝔽_2)`

`DartLean/Slop/Rings/R_217/Def.lean` defines `RING_000217` through the triangular-ring recipe
`[[A, N], [0, B]] = TrivSqZeroExt (A × B) N` at `A = B = N = 𝔽_2`, because that is the
presentation all the machinery in `DartLean/Slop/Triangular/TriangularRing.lean` is written for.  DART's own
description is the literal one: *the upper triangular matrices over the field of two elements*.

This file connects the two, exhibiting the ring isomorphism

`R_217 ≃+* UpperTri.UT 2 𝔽_2`,  `[[a, n], [0, b]] ↦ !![a, n; 0, b]`

onto the subring `UpperTri.UT 2 (ZMod 2)` of upper triangular matrices, defined in
`DartLean/Slop/Products/PiUpperTriangular.lean`.  Nothing else depends on it; it is here so that "`R_217 = T_2(𝔽_2)`" is a theorem rather than a
remark in a docstring. -/

namespace R_217

/-- `[[a, n], [0, b]] ↦ !![a, n; 0, b]`, as a matrix. -/
def toMatrix (p : R_217) : Matrix (Fin 2) (Fin 2) (ZMod 2) :=
  !![p.fst.1, p.entry; 0, p.fst.2]

@[simp] theorem toMatrix_mk (a b n : ZMod 2) : toMatrix (mk a b n) = !![a, n; 0, b] := by
  rw [toMatrix, fst_mk, entry_mk]

theorem toMatrix_mem (p : R_217) : toMatrix p ∈ UpperTri.UT 2 (ZMod 2) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [toMatrix]

/-- `[[a, n], [0, b]] ↦ !![a, n; 0, b]`, into the subring of upper triangular matrices. -/
def toUT (p : R_217) : UpperTri.UT 2 (ZMod 2) := ⟨toMatrix p, toMatrix_mem p⟩

@[simp] theorem coe_toUT (p : R_217) : (toUT p : Matrix (Fin 2) (Fin 2) (ZMod 2)) = toMatrix p :=
  rfl

theorem toMatrix_injective : Function.Injective toMatrix := by
  intro p q h
  obtain ⟨a, b, n, rfl⟩ := exists_mk p
  obtain ⟨a', b', n', rfl⟩ := exists_mk q
  rw [toMatrix_mk, toMatrix_mk] at h
  refine mk_eq_mk_iff.mpr ⟨?_, ?_, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · simpa using congrFun (congrFun h 1) 1
  · simpa using congrFun (congrFun h 0) 1

/-- **`R_217` is the ring of `2 × 2` upper triangular matrices over `𝔽_2`.** -/
def equivUT : R_217 ≃+* UpperTri.UT 2 (ZMod 2) where
  toFun := toUT
  invFun M := mk (M.val 0 0) (M.val 1 1) (M.val 0 1)
  left_inv p := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk p
    simp [toUT]
  right_inv M := by
    refine Subtype.ext ?_
    rw [coe_toUT, toMatrix_mk]
    ext i j
    have hM : M.val 1 0 = 0 := M.property 1 0 (by norm_num)
    fin_cases i <;> fin_cases j <;> simp [hM]
  map_add' p q := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk p
    obtain ⟨a', b', n', rfl⟩ := exists_mk q
    refine Subtype.ext ?_
    rw [mk_add_mk]
    change toMatrix _ = toMatrix _ + toMatrix _
    rw [toMatrix_mk, toMatrix_mk, toMatrix_mk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  map_mul' p q := by
    obtain ⟨a, b, n, rfl⟩ := exists_mk p
    obtain ⟨a', b', n', rfl⟩ := exists_mk q
    refine Subtype.ext ?_
    rw [mk_mul_mk]
    change toMatrix _ = toMatrix _ * toMatrix _
    rw [toMatrix_mk, toMatrix_mk, toMatrix_mk, Matrix.mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

end R_217

end DartLean
