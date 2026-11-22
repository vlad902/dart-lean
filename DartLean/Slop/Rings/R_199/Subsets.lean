module

public import DartLean.Slop.Rings.R_199.Def
public import DartLean.Slop.Rings.R_198.Subsets
public import DartLean.Slop.Matrix.QuaternionMatrixSubsets
public import DartLean.Slop.Rings.R_199.Units

@[expose] public section

namespace DartLean

open Polynomial

open QuatMatSub in
/-- **Nilpotents** of `M₂(ℍ[X])`: the matrices of square zero (a nilpotent `2 × 2` matrix over the
Ore domain `ℍ[X]` squares to zero over its division ring of fractions). -/
theorem R_199_mem_nilpotents_iff (x : R_199) :
    x ∈ nilpotents R_199 ↔ x * x = 0 :=
  isNilpotent_iff_mul_self_eq_zero (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x)

open QuatMatSub in
/-- `nilpotents R_199` as a set (`R_199_mem_nilpotents_iff`). -/
@[dart_ring_fact]
theorem R_199_nilpotents_eq :
    (nilpotents R_199 : Set R_199) = {x : R_199 | x * x = 0} :=
  Set.ext fun y => R_199_mem_nilpotents_iff (x := y)

open QuatMatSub in
/-- **Zero divisors** of `M₂(ℍ[X])`: the matrices not invertible over the division ring of
fractions of `ℍ[X]`. -/
theorem R_199_mem_zeroDivisors_iff (x : R_199) :
    x ∈ zeroDivisors R_199 ↔
      ¬ IsUnit ((show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x).map (ι (Quaternion ℝ)[X])) :=
  mem_zeroDivisors_iff (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x)

open QuatMatSub in
/-- `zeroDivisors R_199` as a set (`R_199_mem_zeroDivisors_iff`). -/
@[dart_ring_fact]
theorem R_199_zeroDivisors_eq :
    (zeroDivisors R_199 : Set R_199) =
      {x : R_199 | ¬ IsUnit
        ((show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x).map (ι (Quaternion ℝ)[X]))} :=
  Set.ext fun y => R_199_mem_zeroDivisors_iff (x := y)

open QuatMatSub in
/-- **Idempotents** of `M₂(ℍ[X])`: the matrices acting on the row space `ℍ[X]²` as a projection
onto a submodule along a complement. -/
theorem R_199_mem_idempotents_iff (x : R_199) :
    x ∈ idempotents R_199 ↔
      ∃ (P Q : Submodule (Quaternion ℝ)[X] (Fin 2 → (Quaternion ℝ)[X])) (h : IsCompl P Q),
        (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x).vecMulLinear = P.projection Q h :=
  isIdempotentElem_iff_vecMulLinear_projection (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x)

open QuatMatSub in
/-- `idempotents R_199` as a set (`R_199_mem_idempotents_iff`). -/
@[dart_ring_fact]
theorem R_199_idempotents_eq :
    (idempotents R_199 : Set R_199) =
      {x : R_199 | ∃ (P Q : Submodule (Quaternion ℝ)[X] (Fin 2 → (Quaternion ℝ)[X]))
        (h : IsCompl P Q), (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x).vecMulLinear =
        P.projection Q h} :=
  Set.ext fun y => R_199_mem_idempotents_iff (x := y)

open R_199 in
/-- **Units** of `M₂(ℍ[X])`: the `x` whose image under the embedding
`Phi : M₂(ℍ[X]) ↪ M₄(ℂ[X])` (`a + bi + cj + dk ↦ [[a + bi, c + di], [-c + di, a - bi]]`,
coefficientwise) has a nonzero constant determinant, i.e. whose reduced norm is a nonzero
constant.  The image of `Phi` is the inverse-closed set of quaternionic matrices. -/
theorem R_199_mem_units_iff (x : R_199) :
    x ∈ units R_199 ↔
      ∃ c : ℂ, c ≠ 0 ∧ (Phi (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x)).det = C c := by
  change IsUnit (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x) ↔ _
  rw [isUnit_iff, Polynomial.isUnit_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    exact ⟨r, hr.ne_zero, h.symm⟩
  · rintro ⟨c, hc, h⟩
    exact ⟨c, isUnit_iff_ne_zero.mpr hc, h.symm⟩

open R_199 in
/-- `units R_199` as a set (`R_199_mem_units_iff`). -/
@[dart_ring_fact]
theorem R_199_units_eq :
    (units R_199 : Set R_199) =
      {x : R_199 | ∃ c : ℂ, c ≠ 0 ∧ (Phi (show Matrix (Fin 2) (Fin 2) (Quaternion ℝ)[X] from x)).det
        = C c} :=
  Set.ext fun y => R_199_mem_units_iff (x := y)

end DartLean
