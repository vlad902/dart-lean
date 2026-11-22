module

public import DartLean.Slop.Rings.R_112.Def
public import Mathlib.Tactic.Linter.Style

@[expose] public section

namespace DartLean

namespace R_112

/-! # `RING_000112` is anti-automorphic: the word-reversal `R_112 ≃+* R_112ᵐᵒᵖ`

`R_112 = ℚ⟨a, b⟩/(a²)` is defined by the single relation `a·a`, which is a *palindrome*, so
reversing words is a well-defined anti-automorphism of the quotient: on the free algebra it is
the algebra map `ℚ⟨a,b⟩ → ℚ⟨a,b⟩ᵐᵒᵖ`, `a ↦ op a`, `b ↦ op b`, and it kills `a²` because
`op a * op a = op (a * a)`.

The point of this file is `R_112.revEquiv : R_112 ≃+* R_112ᵐᵒᵖ`: every `RingProperty` transports
from `.left` to `.right` for this ring by `RingProperty.well_defined`, so no right-handed
argument is ever needed.  It also turns the *left*-regularity statements of
`DartLean/Slop/Rings/R_112/Regular.lean` into their right-handed mirrors, via `rev_a` and
`rev_mul`. -/

/-- Word reversal on the free algebra, as a map to the opposite of the quotient. -/
noncomputable def revFree : R_112Free →ₐ[ℚ] R_112ᵐᵒᵖ :=
  FreeAlgebra.lift ℚ ![MulOpposite.op a, MulOpposite.op b]

@[simp] theorem revFree_A0 : revFree R_112.A0 = MulOpposite.op a := by
  simp [revFree, R_112.A0, FreeAlgebra.lift_ι_apply]

@[simp] theorem revFree_B0 : revFree R_112.B0 = MulOpposite.op b := by
  simp [revFree, R_112.B0, FreeAlgebra.lift_ι_apply]

/-- Word reversal `R_112 →ₐ[ℚ] R_112ᵐᵒᵖ`. -/
noncomputable def revHom : R_112 →ₐ[ℚ] R_112ᵐᵒᵖ :=
  RingQuot.liftAlgHom ℚ ⟨revFree, by
    rintro _ _ ⟨⟩
    rw [map_mul, revFree_A0, ← MulOpposite.op_mul, a_mul_a, MulOpposite.op_zero, map_zero]⟩

@[simp] theorem revHom_mk (x : R_112Free) : revHom (mk x) = revFree x := by
  rw [revHom, mk, RingQuot.liftAlgHom_mkAlgHom_apply]

/-- Word reversal as a self-map of `R_112`; it is an anti-automorphism (`rev_mul`). -/
noncomputable def rev (x : R_112) : R_112 := (revHom x).unop

theorem revHom_a : revHom a = MulOpposite.op a := by
  have h : a = mk R_112.A0 := rfl
  rw [h, revHom_mk, revFree_A0, ← h]

theorem revHom_b : revHom b = MulOpposite.op b := by
  have h : b = mk R_112.B0 := rfl
  rw [h, revHom_mk, revFree_B0, ← h]

@[simp] theorem rev_a : rev a = a := by rw [rev, revHom_a, MulOpposite.unop_op]

@[simp] theorem rev_b : rev b = b := by rw [rev, revHom_b, MulOpposite.unop_op]

@[simp] theorem rev_algebraMap (r : ℚ) :
    rev (algebraMap ℚ R_112 r) = algebraMap ℚ R_112 r := by
  rw [rev, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

theorem rev_add (x y : R_112) : rev (x + y) = rev x + rev y := by
  simp [rev, map_add]

theorem rev_mul (x y : R_112) : rev (x * y) = rev y * rev x := by
  simp [rev, map_mul]

theorem rev_one : rev (1 : R_112) = 1 := by simp [rev]

theorem rev_rev (x : R_112) : rev (rev x) = x := by
  obtain ⟨z, rfl⟩ := mk_surjective x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
      have h : mk (algebraMap ℚ R_112Free r) = algebraMap ℚ R_112 r := mk.commutes r
      rw [h, rev_algebraMap, rev_algebraMap]
  | grade1 i =>
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> decide
      rcases hi with rfl | rfl
      · rw [show mk (FreeAlgebra.ι ℚ 0) = a from rfl, rev_a, rev_a]
      · rw [show mk (FreeAlgebra.ι ℚ 1) = b from rfl, rev_b, rev_b]
  | mul p q hp hq => rw [map_mul, rev_mul, rev_mul, hp, hq]
  | add p q hp hq => rw [map_add, rev_add, rev_add, hp, hq]

theorem rev_eq_zero_iff {x : R_112} : rev x = 0 ↔ x = 0 :=
  ⟨fun h => by rw [← rev_rev x, h, rev, map_zero, MulOpposite.unop_zero], fun h => by
    rw [h, rev, map_zero, MulOpposite.unop_zero]⟩

/-- **`R_112 ≃+* R_112ᵐᵒᵖ`**: `RING_000112` is anti-automorphic, by word reversal. -/
noncomputable def revEquiv : R_112 ≃+* R_112ᵐᵒᵖ where
  toFun x := MulOpposite.op (rev x)
  invFun z := rev z.unop
  left_inv x := by simp [rev_rev]
  right_inv z := by simp [rev_rev]
  map_add' x y := by simp [rev_add]
  map_mul' x y := by
    show MulOpposite.op (rev (x * y)) = MulOpposite.op (rev x) * MulOpposite.op (rev y)
    rw [rev_mul, ← MulOpposite.op_mul]

end R_112

end DartLean
