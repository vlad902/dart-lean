module

public import DartLean.Slop.Rings.R_201.Def
public import DartLean.Slop.Matrix.QuaternionMatrixSubsets
public import DartLean.Slop.Rings.R_201.ReducedNorm

@[expose] public section

namespace DartLean

open Polynomial

/-! # Subsets of `RING_000201 = M₂(ℍ[X])[Y]`

`M₂(ℍ[X])[Y] ≅ M₂(ℍ[X][Y])` (`QuatMatSub.polyMatrixEquiv`), and `ℍ[X][Y]` is an Ore domain
(central norms `p p̄`), so its matrices embed in `M₂(Q)` over the division ring of fractions `Q`. -/

open QuatMatSub

/-- The identification `M₂(ℍ[X])[Y] ≃+* M₂(ℍ[X][Y])`. -/
noncomputable abbrev R_201_matrixEquiv : R_201 ≃+* Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X][X] :=
  polyMatrixEquiv

/-- **Nilpotents** of `M₂(ℍ[X])[Y]`: the elements of square zero. -/
theorem R_201_mem_nilpotents_iff (p : R_201) : p ∈ nilpotents R_201 ↔ p * p = 0 := by
  rw [mem_nilpotents_iff_of_ringEquiv R_201_matrixEquiv]
  change IsNilpotent (R_201_matrixEquiv p) ↔ _
  rw [isNilpotent_iff_mul_self_eq_zero, ← map_mul,
    map_eq_zero_iff _ R_201_matrixEquiv.injective]

/-- `nilpotents R_201` as a set (`R_201_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_201_nilpotents_eq :
    (nilpotents R_201 : Set R_201) = {p : R_201 | p * p = 0} :=
  Set.ext fun y => R_201_mem_nilpotents_iff (p := y)

/-- **Zero divisors** of `M₂(ℍ[X])[Y]`: the elements whose image in `M₂(ℍ[X][Y])` is not
invertible over the division ring of fractions of `ℍ[X][Y]`. -/
theorem R_201_mem_zeroDivisors_iff (p : R_201) :
    p ∈ zeroDivisors R_201 ↔ ¬ IsUnit ((R_201_matrixEquiv p).map (ι (Quaternion ℝ)[X][X])) := by
  rw [mem_zeroDivisors_iff_of_ringEquiv R_201_matrixEquiv]
  exact mem_zeroDivisors_iff _

/-- `zeroDivisors R_201` as a set (`R_201_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_201_zeroDivisors_eq :
    (zeroDivisors R_201 : Set R_201) =
      {p : R_201 | ¬ IsUnit ((R_201_matrixEquiv p).map (ι (Quaternion ℝ)[X][X]))} :=
  Set.ext fun y => R_201_mem_zeroDivisors_iff (p := y)

/-- **Idempotents** of `M₂(ℍ[X])[Y]`: the elements acting on the row space `ℍ[X][Y]²` (through
`M₂(ℍ[X])[Y] ≅ M₂(ℍ[X][Y])`) as a projection onto a submodule along a complement. -/
theorem R_201_mem_idempotents_iff (p : R_201) :
    p ∈ idempotents R_201 ↔
      ∃ (P Q : Submodule (Quaternion ℝ)[X][X] (Fin 2 → (Quaternion ℝ)[X][X])) (h : IsCompl P Q),
        (R_201_matrixEquiv p).vecMulLinear = P.projection Q h := by
  rw [← isIdempotentElem_iff_vecMulLinear_projection]
  change p * p = p ↔ R_201_matrixEquiv p * R_201_matrixEquiv p = R_201_matrixEquiv p
  rw [← map_mul, R_201_matrixEquiv.injective.eq_iff]

/-- `idempotents R_201` as a set (`R_201_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_201_idempotents_eq :
    (idempotents R_201 : Set R_201) =
      {p : R_201 | ∃ (P Q : Submodule (Quaternion ℝ)[X][X] (Fin 2 → (Quaternion ℝ)[X][X]))
        (h : IsCompl P Q), (R_201_matrixEquiv p).vecMulLinear = P.projection Q h} :=
  Set.ext fun y => R_201_mem_idempotents_iff (p := y)

/-- **Units** of `M₂(ℍ[X])[Y]`: the elements whose image in `M₂(ℍ[X][Y])` has reduced norm
(`R201Quat.reducedNorm`, the determinant of the splitting representation in `M₄(ℂ[X][Y])`) a
positive real constant (`R201Quat.isUnit_iff`). -/
theorem R_201_mem_units_iff (p : R_201) :
    p ∈ units R_201 ↔
      ∃ c : ℝ, 0 < c ∧ R201Quat.reducedNorm (R_201_matrixEquiv p) = C (C (c : ℂ)) := by
  change IsUnit p ↔ _
  rw [← R201Quat.isUnit_iff, isUnit_map_iff R_201_matrixEquiv]

/-- `units R_201` as a set (`R_201_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_201_units_eq :
    (units R_201 : Set R_201) =
      {p : R_201 | ∃ c : ℝ, 0 < c ∧ R201Quat.reducedNorm (R_201_matrixEquiv p) = C (C (c : ℂ))} :=
  Set.ext fun y => R_201_mem_units_iff (p := y)

end DartLean
