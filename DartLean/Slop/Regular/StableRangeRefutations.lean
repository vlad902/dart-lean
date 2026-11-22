module

public import DartLean.Slop.Regular.StableRange
public import Mathlib.Algebra.Polynomial.Degree.Units
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section

namespace DartLean

namespace StableRangeRefute

universe u v

/-! # Refuting `PROP_000027` (stable range 1) from an explicit witness

`IsStableRange1 R` says: whenever `x * a + b = 1` there is a `y` with `a + y * b` a unit.  To
refute it one exhibits a single unimodular triple `(a, b, x)` for which no `y` works.  Since
`IsUnit` is preserved by every ring hom, it is enough to rule out the units downstream of a
convenient ring hom `φ : R →+* S` — typically an evaluation/abelianization that turns the ring
into a polynomial ring, where "not a unit" is a degree computation. -/

/-- Refute stable range 1 from an explicit unimodular pair `(a, b)` (witnessed by `x`), checking
non-unitality after pushing forward along a ring hom `φ`. -/
theorem not_isStableRange1_of_hom {R : Type u} {S : Type v} [Ring R] [Ring S] (φ : R →+* S)
    (a b x : R) (hx : x * a + b = 1) (h : ∀ s : S, ¬ IsUnit (φ a + s * φ b)) :
    ¬ IsStableRange1 R := by
  intro hsr
  obtain ⟨y, hy⟩ := hsr a b x hx
  refine h (φ y) ?_
  simpa using hy.map φ

/-- The `φ = id` special case of `not_isStableRange1_of_hom`. -/
theorem not_isStableRange1_of_witness {R : Type u} [Ring R] (a b x : R) (hx : x * a + b = 1)
    (h : ∀ y : R, ¬ IsUnit (a + y * b)) : ¬ IsStableRange1 R :=
  not_isStableRange1_of_hom (RingHom.id R) a b x hx h

/-- No `s : ℚ[X]` makes `X + s(1 - X²)` a unit: a unit of `ℚ[X]` is a constant `c`, and
evaluating at `1` gives `c = 1` while evaluating at `-1` gives `c = -1`.  This is the downstream
half of the `PROP_000027` refutations for `RING_000112`, `RING_000193` and `RING_000103`, all of
which reduce to a polynomial ring by an evaluation/degeneration hom. -/
theorem not_isUnit_X_add_mul_one_sub_X_sq (s : Polynomial ℚ) :
    ¬ IsUnit (Polynomial.X + s * (1 - Polynomial.X ^ 2)) := by
  intro hs
  have hC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_zero_of_isUnit hs)
  have e1 := congrArg (Polynomial.eval (1 : ℚ)) hC
  have e2 := congrArg (Polynomial.eval (-1 : ℚ)) hC
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_pow, one_pow, sub_self, mul_zero, add_zero,
    Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_sub,
    AddMonoidAlgebra.coeff_one_zero, Polynomial.coeff_X_pow, OfNat.zero_ne_ofNat, ↓reduceIte, sub_zero,
    mul_one, zero_add, Polynomial.eval_C, even_two, Even.neg_pow] at e1 e2
  rw [← e1] at e2
  norm_num at e2

end StableRangeRefute

end DartLean
