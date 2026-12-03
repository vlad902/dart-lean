module

public import DartLean.Slop.Rings.R_203.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets

@[expose] public section

namespace DartLean

namespace R_203

open Polynomial

/-- The sum of the principal `2 × 2` minors of a `3 × 3` matrix (the `X`-coefficient of its
characteristic polynomial). -/
noncomputable def minorSum {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) : K :=
  A 0 0 * A 1 1 - A 0 1 * A 1 0 + A 0 0 * A 2 2 - A 0 2 * A 2 0 + A 1 1 * A 2 2 - A 1 2 * A 2 1

/-- The characteristic polynomial of a `3 × 3` matrix:
`X³ - (tr A) X² + (principal 2 × 2 minor sum) X - det A`. -/
theorem charpoly_fin_three {K : Type*} [CommRing K] (A : Matrix (Fin 3) (Fin 3) K) :
    A.charpoly = X ^ 3 - C A.trace * X ^ 2 + C (minorSum A) * X - C A.det := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.trace_fin_three, Matrix.det_fin_three, minorSum]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue, ite_true,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false, map_add, map_sub,
    map_mul]
  ring

/-- Over a reduced commutative ring a `3 × 3` matrix is nilpotent iff its trace, its sum of
principal `2 × 2` minors and its determinant all vanish (i.e. `charpoly A = X ^ 3`). -/
theorem isNilpotent_iff {K : Type*} [CommRing K] [IsReduced K] (A : Matrix (Fin 3) (Fin 3) K) :
    IsNilpotent A ↔ A.trace = 0 ∧ minorSum A = 0 ∧ A.det = 0 := by
  constructor
  · intro hA
    have h0 : A.charpoly - X ^ Fintype.card (Fin 3) = 0 := by
      ext i
      exact (Polynomial.isNilpotent_iff.mp
        (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA) i).eq_zero
    rw [Fintype.card_fin, charpoly_fin_three] at h0
    have h2 := congrArg (fun p : K[X] => p.coeff 2) h0
    have h1 := congrArg (fun p : K[X] => p.coeff 1) h0
    have h00 := congrArg (fun p : K[X] => p.coeff 0) h0
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.coe_sub,
      Finsupp.coe_add, Pi.sub_apply, Pi.add_apply, coeff_X_pow, Nat.reduceEqDiff, ↓reduceIte,
      coeff_C_mul, mul_one, zero_sub, coeff_mul_X, coeff_C_succ, add_zero, sub_zero,
      AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, neg_eq_zero,
      OfNat.one_ne_ofNat, mul_zero, sub_self, coeff_C, zero_add, OfNat.zero_ne_ofNat,
      mul_coeff_zero, coeff_X, one_ne_zero] at h2 h1 h00
    exact ⟨h2, h1, h00⟩
  · rintro ⟨ht, hm, hd⟩
    refine ⟨3, ?_⟩
    have := Matrix.aeval_self_charpoly A
    rwa [charpoly_fin_three, ht, hm, hd, map_zero, zero_mul, sub_zero, zero_mul, add_zero, sub_zero,
      map_pow, Polynomial.aeval_X] at this

end R_203

/-- **Nilpotents** of `M_3` over the domain `R_202`: the matrices with characteristic polynomial
`X ^ 3`, i.e. trace, sum of principal `2 × 2` minors and determinant all zero. -/
theorem R_203_mem_nilpotents_iff (x : R_203) :
    x ∈ nilpotents R_203 ↔
      (x : Matrix (Fin 3) (Fin 3) R_202).trace = 0 ∧
      R_203.minorSum (x : Matrix (Fin 3) (Fin 3) R_202) = 0 ∧
      (x : Matrix (Fin 3) (Fin 3) R_202).det = 0 :=
  R_203.isNilpotent_iff (x : Matrix (Fin 3) (Fin 3) R_202)

/-- `nilpotents R_203` as a set (`R_203_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_203_nilpotents_eq :
    (nilpotents R_203 : Set R_203) =
      {x : R_203 | (x : Matrix (Fin 3) (Fin 3) R_202).trace = 0 ∧
        R_203.minorSum (x : Matrix (Fin 3) (Fin 3) R_202) = 0 ∧
        (x : Matrix (Fin 3) (Fin 3) R_202).det = 0} :=
  Set.ext fun y => R_203_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_3`: the matrices acting on the free module of rank 3 as the projection
onto a submodule along a complement. -/
theorem R_203_mem_idempotents_iff (x : R_203) :
    x ∈ idempotents R_203 ↔
      ∃ (p q : Submodule R_202 (Fin 3 → R_202)) (h : IsCompl p q),
        Matrix.toLin' (x : Matrix (Fin 3) (Fin 3) R_202) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (x : Matrix (Fin 3) (Fin 3) R_202)

/-- `idempotents R_203` as a set (`R_203_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_203_idempotents_eq :
    (idempotents R_203 : Set R_203) =
      {x : R_203 | ∃ (p q : Submodule R_202 (Fin 3 → R_202)) (h : IsCompl p q), Matrix.toLin'
        (x : Matrix (Fin 3) (Fin 3) R_202) = p.projection q h} :=
  Set.ext fun y => R_203_mem_idempotents_iff (x := y)

/-- **Zero divisors** of `M_3` over the domain: the matrices with zero determinant. -/
theorem R_203_mem_zeroDivisors_iff (x : R_203) :
    x ∈ zeroDivisors R_203 ↔ Matrix.det (x : Matrix (Fin 3) (Fin 3) R_202) = 0 :=
  matrix_mem_zeroDivisors_iff_det_eq_zero (x : Matrix (Fin 3) (Fin 3) R_202)

/-- `zeroDivisors R_203` as a set (`R_203_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_203_zeroDivisors_eq :
    (zeroDivisors R_203 : Set R_203) =
      {x : R_203 | Matrix.det (x : Matrix (Fin 3) (Fin 3) R_202) = 0} :=
  Set.ext fun y => R_203_mem_zeroDivisors_iff (x := y)

/-- **Units** of `M_3` over the commutative ring `R_202`: the matrices with invertible determinant. -/
theorem R_203_mem_units_iff (x : R_203) :
    x ∈ units R_203 ↔ IsUnit (Matrix.det (x : Matrix (Fin 3) (Fin 3) R_202)) :=
  Matrix.isUnit_iff_isUnit_det (x : Matrix (Fin 3) (Fin 3) R_202)

/-- `units R_203` as a set (`R_203_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_203_units_eq :
    (units R_203 : Set R_203) =
      {x : R_203 | IsUnit (Matrix.det (x : Matrix (Fin 3) (Fin 3) R_202))} :=
  Set.ext fun y => R_203_mem_units_iff (x := y)

end DartLean
