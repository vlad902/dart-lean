module

public import DartLean.Slop.Triangular.TriangularRing
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-! # Matrix rings of triangular rings

Regroup the three entries of a matrix over a triangular ring into two
diagonal matrices and one matrix over the off-diagonal bimodule.
-/

namespace DartLean.Triangular

open scoped Matrix
open MulOpposite

variable {ι A B M : Type*} [Fintype ι] [DecidableEq ι]
  [Ring A] [Ring B] [AddCommGroup M] [Module A M] [Module Bᵐᵒᵖ M]
  [SMulCommClass A Bᵐᵒᵖ M]

/-- Matrix-valued off-diagonal entries, with matrix multiplication actions. -/
@[reducible] def MatrixBimodule (ι _A _B M : Type*) := Matrix ι ι M

namespace MatrixBimodule

instance : AddCommGroup (MatrixBimodule ι A B M) :=
  inferInstanceAs (AddCommGroup (Matrix ι ι M))

instance : Module (Matrix ι ι A) (MatrixBimodule ι A B M) where
  smul a m := fun i j ↦ ∑ k, a i k • m k j
  one_smul m := by
    funext i j
    change (∑ k, (1 : Matrix ι ι A) i k • m k j) = m i j
    classical
    simp [Matrix.one_apply, ite_smul]
  mul_smul a b m := by
    funext i j
    change (∑ k, (a * b) i k • m k j) = ∑ k, a i k • ∑ l, b k l • m l j
    simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  smul_zero a := by
    funext i j
    change (∑ _ : ι, _ • (0 : M)) = 0
    simp only [smul_zero, Finset.sum_const_zero]
  smul_add a m n := by
    funext i j
    change (∑ k, a i k • (m k j + n k j)) = (∑ k, a i k • m k j) + ∑ k, a i k • n k j
    simp_rw [smul_add, Finset.sum_add_distrib]
  add_smul a b m := by
    funext i j
    change (∑ k, (a i k + b i k) • m k j) = (∑ k, a i k • m k j) + ∑ k, b i k • m k j
    simp_rw [add_smul, Finset.sum_add_distrib]
  zero_smul m := by
    funext i j
    change (∑ _ : ι, (0 : A) • _) = 0
    simp

instance : Module (Matrix ι ι B)ᵐᵒᵖ (MatrixBimodule ι A B M) where
  smul b m := fun i j ↦ ∑ k, op (b.unop k j) • m i k
  one_smul m := by
    funext i j
    change (∑ k, op ((1 : Matrix ι ι B) k j) • m i k) = m i j
    classical
    simp [Matrix.one_apply, apply_ite, ite_smul, eq_comm]
  mul_smul a b m := by
    funext i j
    change (∑ k, op ((b.unop * a.unop) k j) • m i k) =
      ∑ k, op (a.unop k j) • ∑ l, op (b.unop l k) • m i l
    have hop (f : ι → B) : op (∑ k, f k) = ∑ k, op (f k) :=
      map_sum (MulOpposite.opAddEquiv : B ≃+ Bᵐᵒᵖ) f Finset.univ
    simp only [Matrix.mul_apply, hop, Finset.sum_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    congr 1
    funext k
    congr 1
    funext l
    rw [← mul_smul, ← op_mul]
  smul_zero b := by
    funext i j
    change (∑ _ : ι, _ • (0 : M)) = 0
    simp only [smul_zero, Finset.sum_const_zero]
  smul_add b m n := by
    funext i j
    change (∑ k, op (b.unop k j) • (m i k + n i k)) =
      (∑ k, op (b.unop k j) • m i k) + ∑ k, op (b.unop k j) • n i k
    simp_rw [smul_add, Finset.sum_add_distrib]
  add_smul a b m := by
    funext i j
    change (∑ k, op (a.unop k j + b.unop k j) • m i k) =
      (∑ k, op (a.unop k j) • m i k) + ∑ k, op (b.unop k j) • m i k
    simp_rw [op_add, add_smul, Finset.sum_add_distrib]
  zero_smul m := by
    funext i j
    change (∑ _ : ι, op (0 : B) • _) = 0
    simp

instance : SMulCommClass (Matrix ι ι A) (Matrix ι ι B)ᵐᵒᵖ (MatrixBimodule ι A B M) where
  smul_comm a b m := by
    funext i j
    change (∑ k, a i k • ∑ l, op (b.unop l j) • m k l) =
      ∑ l, op (b.unop l j) • ∑ k, a i k • m k l
    simp_rw [Finset.smul_sum, smul_comm (a _ _)]
    exact Finset.sum_comm

end MatrixBimodule

omit [Ring B] [Module Bᵐᵒᵖ M] [SMulCommClass A Bᵐᵒᵖ M] in
theorem matrixBimodule_smul_apply (a : Matrix ι ι A) (m : MatrixBimodule ι A B M)
    (i j : ι) : (a • m) i j = ∑ k, a i k • m k j := rfl

/-- Regroup a matrix of triangular entries into a triangular ring of matrix entries. -/
def matrixEquiv :
    Matrix ι ι (Triangular A B M) ≃+*
      Triangular (Matrix ι ι A) (Matrix ι ι B) (MatrixBimodule ι A B M) where
  toFun x :=
    ((fun i j ↦ (x i j).fst.1, fun i j ↦ (x i j).fst.2),
      TriBimod.of (fun i j ↦ (x i j).snd.val))
  invFun x i j :=
    ((x.fst.1 i j, x.fst.2 i j), TriBimod.of (x.snd.val i j))
  left_inv x := by rfl
  right_inv x := by rfl
  map_add' x y := by
    apply Triangular.ext <;> rfl
  map_mul' x y := by
    apply Triangular.ext
    · apply Prod.ext <;> funext i j
      · change (∑ k, x i k * y k j).fst.1 = ∑ k, (x i k).fst.1 * (y k j).fst.1
        simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, Prod.fst_sum, Prod.fst_mul]
      · change (∑ k, x i k * y k j).fst.2 = ∑ k, (x i k).fst.2 * (y k j).fst.2
        simp only [TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul, Prod.snd_sum, Prod.snd_mul]
    · apply TriBimod.val_injective
      funext i j
      change (∑ k, x i k * y k j).snd.val =
        (∑ k, (x i k).fst.1 • (y k j).snd.val) +
          ∑ k, op (y k j).fst.2 • (x i k).snd.val
      simp only [TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, TriBimod.smul_def,
        TriBimod.op_smul_def, Finset.sum_add_distrib]
      rfl

end DartLean.Triangular
