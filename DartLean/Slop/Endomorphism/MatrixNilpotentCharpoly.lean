module

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.CategoryTheory.Category.Init
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Nat.Totient
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

/-! # Nilpotent matrices over a reduced commutative ring via the characteristic polynomial

* `matrix_isNilpotent_iff_charpoly_eq_X_pow`: over a reduced commutative ring, an `n × n` matrix
  `A` is nilpotent iff its characteristic polynomial is `X ^ card n`.
* `matrix_fin_two_isNilpotent_iff`: for `2 × 2` matrices, nilpotent iff trace and determinant
  vanish.
-/

@[expose] public section

namespace DartLean

/-- Over a reduced commutative ring an `n × n` matrix is nilpotent iff `charpoly A = X ^ card n`. -/
theorem matrix_isNilpotent_iff_charpoly_eq_X_pow {n K : Type*} [Fintype n] [DecidableEq n]
    [CommRing K] [IsReduced K] (A : Matrix n n K) :
    IsNilpotent A ↔ A.charpoly = Polynomial.X ^ Fintype.card n := by
  refine ⟨fun hA => ?_, fun hc => ?_⟩
  · have h0 : A.charpoly - Polynomial.X ^ Fintype.card n = 0 := by
      ext i
      exact (Polynomial.isNilpotent_iff.mp
        (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA) i).eq_zero
    exact sub_eq_zero.mp h0
  · refine ⟨Fintype.card n, ?_⟩
    have := Matrix.aeval_self_charpoly A
    rwa [hc, map_pow, Polynomial.aeval_X] at this

/-- Over a nontrivial reduced commutative ring a `2 × 2` matrix is nilpotent iff its trace and
determinant vanish. -/
theorem matrix_fin_two_isNilpotent_iff {K : Type*} [CommRing K] [IsReduced K] [Nontrivial K]
    (B : Matrix (Fin 2) (Fin 2) K) : IsNilpotent B ↔ B.trace = 0 ∧ B.det = 0 := by
  rw [matrix_isNilpotent_iff_charpoly_eq_X_pow, Fintype.card_fin, Matrix.charpoly_fin_two]
  constructor
  · intro h
    have h1 := congrArg (fun p : Polynomial K => p.coeff 1) h
    have h0 := congrArg (fun p : Polynomial K => p.coeff 0) h
    refine ⟨?_, ?_⟩
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using h1
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using h0
  · rintro ⟨ht, hd⟩
    simp [ht, hd]

end DartLean
