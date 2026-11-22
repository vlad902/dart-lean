module

public import DartLean.Slop.Rings.R_203.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets

@[expose] public section

namespace DartLean

/-- **Nilpotents** of `M_3` over the reduced ring: the matrices `A` with `A ^ 3 = 0`. -/
theorem R_203_mem_nilpotents_iff (x : R_203) :
    x ∈ nilpotents R_203 ↔ (show Matrix (Fin 3) (Fin 3) R_202 from x) ^ 3 = 0 := by
  have h := matrix_isNilpotent_iff_pow_card_eq_zero (show Matrix (Fin 3) (Fin 3) R_202 from x)
  rw [Fintype.card_fin] at h
  exact h

/-- `nilpotents R_203` as a set (`R_203_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_203_nilpotents_eq :
    (nilpotents R_203 : Set R_203) =
      {x : R_203 | (show Matrix (Fin 3) (Fin 3) R_202 from x) ^ 3 = 0} :=
  Set.ext fun y => R_203_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_3`: the matrices acting on the free module of rank 3 as the projection
onto a submodule along a complement. -/
theorem R_203_mem_idempotents_iff (x : R_203) :
    x ∈ idempotents R_203 ↔
      ∃ (p q : Submodule R_202 (Fin 3 → R_202)) (h : IsCompl p q),
        Matrix.toLin' (show Matrix (Fin 3) (Fin 3) R_202 from x) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (show Matrix (Fin 3) (Fin 3) R_202 from x)

/-- `idempotents R_203` as a set (`R_203_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_203_idempotents_eq :
    (idempotents R_203 : Set R_203) =
      {x : R_203 | ∃ (p q : Submodule R_202 (Fin 3 → R_202)) (h : IsCompl p q), Matrix.toLin'
        (show Matrix (Fin 3) (Fin 3) R_202 from x) = p.projection q h} :=
  Set.ext fun y => R_203_mem_idempotents_iff (x := y)

/-- **Zero divisors** of `M_3` over the domain: the matrices with zero determinant. -/
theorem R_203_mem_zeroDivisors_iff (x : R_203) :
    x ∈ zeroDivisors R_203 ↔ Matrix.det (show Matrix (Fin 3) (Fin 3) R_202 from x) = 0 :=
  matrix_mem_zeroDivisors_iff_det_eq_zero (show Matrix (Fin 3) (Fin 3) R_202 from x)

/-- `zeroDivisors R_203` as a set (`R_203_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_203_zeroDivisors_eq :
    (zeroDivisors R_203 : Set R_203) =
      {x : R_203 | Matrix.det (show Matrix (Fin 3) (Fin 3) R_202 from x) = 0} :=
  Set.ext fun y => R_203_mem_zeroDivisors_iff (x := y)

/-- **Units** of `M_3` over the commutative ring `R_202`: the matrices with invertible determinant. -/
theorem R_203_mem_units_iff (x : R_203) :
    x ∈ units R_203 ↔ IsUnit (Matrix.det (show Matrix (Fin 3) (Fin 3) R_202 from x)) :=
  Matrix.isUnit_iff_isUnit_det (show Matrix (Fin 3) (Fin 3) R_202 from x)

/-- `units R_203` as a set (`R_203_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_203_units_eq :
    (units R_203 : Set R_203) =
      {x : R_203 | IsUnit (Matrix.det (show Matrix (Fin 3) (Fin 3) R_202 from x))} :=
  Set.ext fun y => R_203_mem_units_iff (x := y)

end DartLean
