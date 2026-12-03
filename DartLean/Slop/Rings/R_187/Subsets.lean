module

public import DartLean.Slop.Radicals.MatrixJacobson
public import DartLean.Slop.Rings.R_186.P_26
public import DartLean.Slop.Rings.R_187.Def
public import DartLean.Slop.Endomorphism.OperatorRingSubsets
public import DartLean.Slop.Endomorphism.MatrixNilpotentCharpoly

@[expose] public section

namespace DartLean

/-- **`SUBSET_000001` (Jacobson radical) for `RING_000187 = M₂(R_186)`**: `J(M₂(S)) = M₂(J(S))`
with `J(S) = f·S = ker (S ↠ ℚ[a,b,c]/(a²-a+bc))`. -/
@[dart_ring_fact]
theorem R_187_jacobson_eq :
    Ring.jacobson R_187 = (RingHom.ker R_186.Core.toA).matrix (Fin 2) := by
  have hj : Ring.jacobson R_187 = Ring.jacobson (Matrix (Fin 2) (Fin 2) R_186) := rfl
  rw [hj, ring_jacobson_matrix, DartLean.R_186_jacobson_eq]

/-- A matrix over `R_186` is a unit iff the determinant of its image over
`A = ℚ[a,b,c]/(a²-a+bc)` is a unit. -/
theorem R_187_mem_units_iff (x : R_187) :
    x ∈ units R_187 ↔ IsUnit ((x : Matrix (Fin 2) (Fin 2) R_186).map R_186.Core.toA).det := by
  change IsUnit (x : Matrix (Fin 2) (Fin 2) R_186) ↔ _
  refine Matrix.isUnit_iff_isUnit_det_map_of_ker_le_jacobson R_186.Core.toA R_186.Core.toA_surjective
    (fun M hM => ?_)
  change M ∈ Ring.jacobson R_187
  rw [R_187_jacobson_eq]
  exact fun i j => RingHom.mem_ker.mpr (by simpa using congrFun (congrFun hM i) j)

/-- `units R_187` as a set (`R_187_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_187_units_eq :
    (units R_187 : Set R_187) =
      {x : R_187 | IsUnit ((x : Matrix (Fin 2) (Fin 2) R_186).map R_186.Core.toA).det} :=
  Set.ext fun y => R_187_mem_units_iff (x := y)

/-- **Nilpotents** of `M_2` over the domain `R_186`: the matrices with zero trace and zero
determinant. -/
theorem R_187_mem_nilpotents_iff (x : R_187) :
    x ∈ nilpotents R_187 ↔
      (x : Matrix (Fin 2) (Fin 2) R_186).trace = 0 ∧ (x : Matrix (Fin 2) (Fin 2) R_186).det = 0 :=
  matrix_fin_two_isNilpotent_iff (x : Matrix (Fin 2) (Fin 2) R_186)

/-- `nilpotents R_187` as a set (`R_187_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_187_nilpotents_eq :
    (nilpotents R_187 : Set R_187) =
      {x : R_187 | (x : Matrix (Fin 2) (Fin 2) R_186).trace = 0 ∧
        (x : Matrix (Fin 2) (Fin 2) R_186).det = 0} :=
  Set.ext fun y => R_187_mem_nilpotents_iff (x := y)

/-- **Idempotents** of `M_2`: the matrices acting on the free module of rank 2 as the projection
onto a submodule along a complement. -/
theorem R_187_mem_idempotents_iff (x : R_187) :
    x ∈ idempotents R_187 ↔
      ∃ (p q : Submodule R_186 (Fin 2 → R_186)) (h : IsCompl p q),
        Matrix.toLin' (x : Matrix (Fin 2) (Fin 2) R_186) = p.projection q h :=
  matrix_isIdempotentElem_iff_exists_projection (x : Matrix (Fin 2) (Fin 2) R_186)

/-- `idempotents R_187` as a set (`R_187_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_187_idempotents_eq :
    (idempotents R_187 : Set R_187) =
      {x : R_187 | ∃ (p q : Submodule R_186 (Fin 2 → R_186)) (h : IsCompl p q), Matrix.toLin'
        (x : Matrix (Fin 2) (Fin 2) R_186) = p.projection q h} :=
  Set.ext fun y => R_187_mem_idempotents_iff (x := y)

/-- **Zero divisors** of `M_2` over the domain: the matrices with zero determinant. -/
theorem R_187_mem_zeroDivisors_iff (x : R_187) :
    x ∈ zeroDivisors R_187 ↔ Matrix.det (x : Matrix (Fin 2) (Fin 2) R_186) = 0 :=
  matrix_mem_zeroDivisors_iff_det_eq_zero (x : Matrix (Fin 2) (Fin 2) R_186)

/-- `zeroDivisors R_187` as a set (`R_187_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_187_zeroDivisors_eq :
    (zeroDivisors R_187 : Set R_187) =
      {x : R_187 | Matrix.det (x : Matrix (Fin 2) (Fin 2) R_186) = 0} :=
  Set.ext fun y => R_187_mem_zeroDivisors_iff (x := y)

end DartLean
