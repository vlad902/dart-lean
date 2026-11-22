module

public import Mathlib.Algebra.Quaternion
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.LinearAlgebra.Matrix.Ideal
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-- `Ring.jacobson R` (the intersection of all maximal left ideals) is the `Ideal.jacobson` of `⊥`.
Both sides are `sInf {I : Ideal R | I.IsMaximal}`; no commutativity is needed. -/
theorem jacobson_eq_ideal_jacobson_bot (R : Type*) [Ring R] :
    Ring.jacobson R = Ideal.jacobson (⊥ : Ideal R) := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.jacobson]
  simp

/-- The Jacobson radical of `D[X]` is trivial whenever `D` is a nontrivial ring without zero
divisors — in particular for `D` a (possibly noncommutative) division ring.

No analogue of Amitsur's theorem is needed: if `p ∈ J(D[X])` then `Ideal.mem_jacobson_iff`
(which holds for any `[Ring R]`) applied with `y = X` produces `z` with `z * (X * p + 1) = 1`,
and degrees are additive over a domain, so `0 = z.natDegree + (X * p + 1).natDegree`. If `p ≠ 0`
then `(X * p + 1).natDegree = 1 + p.natDegree ≥ 1`, a contradiction. -/
theorem jacobson_polynomial_eq_bot (D : Type*) [Ring D] [Nontrivial D] [NoZeroDivisors D] :
    Ring.jacobson (Polynomial D) = ⊥ := by
  classical
  rw [jacobson_eq_ideal_jacobson_bot]
  refine eq_bot_iff.mpr fun p hp => ?_
  obtain ⟨z, hz⟩ := (Ideal.mem_jacobson_iff.1 hp) Polynomial.X
  rw [Ideal.mem_bot, sub_eq_zero] at hz
  have key : z * (Polynomial.X * p + 1) = 1 := by rw [mul_add, mul_one, ← mul_assoc]; exact hz
  by_contra hp0
  have hxp : Polynomial.X * p + 1 ≠ 0 :=
    fun h => zero_ne_one (by rw [h, mul_zero] at key; exact key)
  have hz0 : z ≠ 0 := by rintro rfl; simp at key
  have hdeg : z.natDegree + (Polynomial.X * p + 1).natDegree = 0 := by
    rw [← Polynomial.natDegree_mul hz0 hxp, key, Polynomial.natDegree_one]
  have h1 : (Polynomial.X * p + 1).natDegree = 1 + p.natDegree := by
    rw [← Polynomial.C_1, Polynomial.natDegree_add_C,
      Polynomial.natDegree_mul Polynomial.X_ne_zero hp0, Polynomial.natDegree_X]
  omega

/-- Morita-style transport of a trivial Jacobson radical along `R ↦ Mₙ(R)`, from Mathlib's
`TwoSidedIdeal.matrix_jacobson_bot` (`J(Mₙ(R)) = Mₙ(J(R))`, valid for any `[Ring R]`). -/
theorem jacobson_matrix_eq_bot {R : Type*} [Ring R] {n : Type*} [Fintype n] [DecidableEq n]
    (h : Ring.jacobson R = ⊥) : Ring.jacobson (Matrix n n R) = ⊥ := by
  rw [jacobson_eq_ideal_jacobson_bot] at h ⊢
  rw [← TwoSidedIdeal.bot_asIdeal, ← TwoSidedIdeal.asIdeal_jacobson,
    ← TwoSidedIdeal.matrix_jacobson_bot (n := n), TwoSidedIdeal.asIdeal_matrix,
    TwoSidedIdeal.asIdeal_jacobson, TwoSidedIdeal.bot_asIdeal, h, Ideal.matrix_bot,
    TwoSidedIdeal.bot_asIdeal]

-- `R_198` is `ℍ[X]`, i.e. `Polynomial (Quaternion ℝ)`.
@[implicit_reducible]
def R_198 := Polynomial (Quaternion ℝ)

noncomputable instance : Ring R_198 := inferInstanceAs (Ring (Polynomial (Quaternion ℝ)))

noncomputable instance : IsDomain R_198 := inferInstanceAs (IsDomain (Polynomial (Quaternion ℝ)))

-- DART lists no Krull dimension for `R_198` (it's noncommutative anyway, so `ringKrullDim` — which
-- needs `CommSemiring` — wouldn't even be statable). It does list "global dimension = 1", but
-- that dimension has no corresponding lemma name in this repo's template, so it's omitted.

attribute [dart_ring] R_198

end DartLean
