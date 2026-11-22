module

public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.PolynomialAlgebra

/-! # Matrices of polynomials over a noncommutative ring

`matPolyEquivNC : Matrix n n A[X] ≃ₐ (Matrix n n A)[X]` for noncommutative `A`.
-/

@[expose] public section

open Polynomial TensorProduct

universe u v w

namespace DartLean

noncomputable section

/-- `rightComm` for a tensor product of three `R`-algebras: `(A ⊗ B) ⊗ C ≃ (A ⊗ C) ⊗ B`.
None of the three algebras needs to be commutative. -/
def tensorRightComm (R A B C : Type*) [CommSemiring R] [Semiring A] [Semiring B] [Semiring C]
    [Algebra R A] [Algebra R B] [Algebra R C] :
    (A ⊗[R] B) ⊗[R] C ≃ₐ[R] (A ⊗[R] C) ⊗[R] B :=
  (Algebra.TensorProduct.assoc R R R A B C).trans <|
    (Algebra.TensorProduct.congr AlgEquiv.refl (Algebra.TensorProduct.comm R B C)).trans
      (Algebra.TensorProduct.assoc R R R A C B).symm

/-- **`Mₙ(A[X]) ≃ₐ (Mₙ A)[X]` for a not necessarily commutative coefficient algebra `A`.**
Mathlib's `matPolyEquiv` is the special case `A = R` (it requires the coefficient ring to be
commutative). -/
def matPolyEquivNC (R : Type*) (A : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    {n : Type w} [DecidableEq n] [Fintype n] :
    Matrix n n A[X] ≃ₐ[R] (Matrix n n A)[X] :=
  ((matrixEquivTensor n R A[X]).trans
    (((Algebra.TensorProduct.congr (polyEquivTensor R A) AlgEquiv.refl).trans
      (tensorRightComm R A R[X] (Matrix n n R))).trans
      (Algebra.TensorProduct.congr (matrixEquivTensor n R A).symm AlgEquiv.refl))).trans
    (polyEquivTensor R (Matrix n n A)).symm

end

end DartLean
