module

public import DartLean.Slop.Products.PiUpperTriangular
public import DartLean.Slop.Triangular.UpperTriJacobson

/-! # Socle of upper triangular matrices over a field

`UpperTri.unit` is the strictly upper triangular matrix unit `E_{a b}`, with
`UpperTri.unit_mem_jacobson`. `UpperTri.mem_socle_iff` describes the left socle of `UT m K`,
and `UpperTri.isArtinianRing_UT_op` and `UpperTri.op_mem_socle_iff` the socle of `(UT m K)ᵐᵒᵖ`.
-/

@[expose] public section

namespace DartLean

namespace UpperTri

variable {K : Type*} [Field K] {m : ℕ}

/-- The matrix unit `E_{a b}` with `a < b`, as a strictly upper triangular element of `UT m K`. -/
def unit (a b : Fin m) (hab : (a : ℕ) < b) : UT m K :=
  ⟨Matrix.single a b 1, fun i j hij => by
    simp only [Matrix.single_apply]
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    omega⟩

theorem unit_mem_jacobson (a b : Fin m) (hab : (a : ℕ) < b) :
    unit (K := K) a b hab ∈ Ring.jacobson (UT m K) := by
  rw [mem_jacobson_iff]
  intro i
  simp only [unit, Matrix.single_apply]
  rw [ite_eq_right]
  rintro ⟨rfl, h⟩
  omega

/-- **Left socle of `T_m(K)`**: the matrices supported on the first row. -/
theorem mem_socle_iff (x : UT m K) :
    x ∈ Ring.socle (UT m K) ↔ ∀ i j : Fin m, 0 < (i : ℕ) → x.val i j = 0 := by
  have : IsArtinianRing (UT m K) := isArtinianRing_UT m K
  rw [mem_socle_iff_of_isArtinianRing]
  constructor
  · intro h i j hi
    have h0 : 0 < m := i.pos
    have := congrArg (fun y : UT m K => y.val ⟨0, h0⟩ j) (h _ (unit_mem_jacobson (K := K) ⟨0, h0⟩ i hi))
    simpa [unit, Matrix.mul_apply, Matrix.single_apply] using this
  · intro hx j hj
    rw [mem_jacobson_iff] at hj
    refine Subtype.ext (Matrix.ext fun a c => ?_)
    change (j.val * x.val) a c = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : 0 < (b : ℕ)
    · rw [hx b c hb, mul_zero]
    · have hb0 : (b : ℕ) = 0 := by omega
      have : j.val a b = 0 := by
        by_cases hab : a = b
        · subst hab; exact hj a
        · exact j.property a b (by have := Fin.val_ne_of_ne hab; omega)
      rw [this, zero_mul]

theorem isArtinianRing_UT_op : IsArtinianRing (UT m K)ᵐᵒᵖ :=
  haveI := isArtinianRing_UT m K
  RingEquiv.isArtinianRing (R := UT m K) (antiEquivOp m K)

/-- **Right socle of `T_m(K)`**: the matrices supported on the last column. -/
theorem op_mem_socle_iff (x : UT m K) :
    MulOpposite.op x ∈ Ring.socle (UT m K)ᵐᵒᵖ ↔ ∀ i j : Fin m, (j : ℕ) + 1 < m → x.val i j = 0 := by
  have : IsArtinianRing (UT m K)ᵐᵒᵖ := isArtinianRing_UT_op
  rw [op_mem_socle_iff_of_isArtinianRing]
  constructor
  · intro h i j hj
    have hm : 0 < m := by omega
    have hl : (j : ℕ) < m - 1 := by omega
    let L : Fin m := ⟨m - 1, by omega⟩
    have := congrArg (fun y : UT m K => y.val i L) (h _ (unit_mem_jacobson (K := K) j L (by simp only [L]; omega)))
    simpa [unit, Matrix.mul_apply, Matrix.single_apply] using this
  · intro hx j hj
    rw [mem_jacobson_iff] at hj
    refine Subtype.ext (Matrix.ext fun a c => ?_)
    change (x.val * j.val) a c = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : (b : ℕ) + 1 < m
    · rw [hx a b hb, zero_mul]
    · have hb0 : (b : ℕ) + 1 = m := by have := b.isLt; omega
      have : j.val b c = 0 := by
        by_cases hbc : b = c
        · subst hbc; exact hj b
        · exact j.property b c (by have := Fin.val_ne_of_ne hbc; have := c.isLt; omega)
      rw [this, mul_zero]

end UpperTri

end DartLean
