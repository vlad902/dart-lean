module

public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import DartLean.Slop.RingProperties.P_88.Def

@[expose] public section

/-! # Every commutative ring is a quotient of a polynomial ring over `ℤ`

`MvPolynomial A ℤ ↠ A` via `X_a ↦ a` (`imageOf_mvPolynomial_int`). The polynomial ring
`ℤ[X_a : a ∈ A]` (any number of variables) is a UFD domain with `J = 0`
(`MvPolynomial.jacobson_eq_bot_of_isDomain`), so any property that every such polynomial ring has
but some commutative ring lacks fails `MP_4`. Mathlib only has Jacobson-ring results for finitely
many variables; the `J = 0` proof here is the direct units argument: if `f ∈ J` then
`f * X_i + 1` is a unit, hence a constant, which forces `f = 0` by comparing total degrees. -/

namespace DartLean

open MvPolynomial

/-- **`J(R[X_i : i ∈ σ]) = 0`** for a domain `R` and a nonempty set of variables `σ`. -/
theorem MvPolynomial.jacobson_eq_bot_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    [Nonempty σ] : Ring.jacobson (MvPolynomial σ R) = ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  refine le_antisymm (fun f hf => ?_) bot_le
  rw [Ring.mem_jacobson_iff] at hf
  rw [Submodule.mem_bot]
  by_contra hf0
  obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp (hf (X i))
  have h1 : f * X i = C (r - 1) := by rw [map_sub, ← hr, map_one, add_sub_cancel_right]
  have h2 := congrArg MvPolynomial.totalDegree h1
  rw [totalDegree_mul_of_isDomain hf0 (X_ne_zero i), totalDegree_X, totalDegree_C] at h2
  omega

/-- A commutative ring `A` is a homomorphic image of `ℤ[X_a : a ∈ A]`. -/
theorem imageOf_mvPolynomial_int (A : Type*) [CommRing A] : ImageOf A (MvPolynomial A ℤ) :=
  ⟨(MvPolynomial.aeval (R := ℤ) (fun a : A => a)).toRingHom,
    fun a => ⟨X a, by simp⟩⟩

/-- `ℤ[X_a : a ∈ σ]` satisfies ACC on principal ideals: it is a UFD domain. -/
theorem P_88_left_mvPolynomial_int (σ : Type*) : P_88.left (MvPolynomial σ ℤ) :=
  Ideal.setOfPred_isPrincipal_wellFoundedOn_gt

end DartLean
