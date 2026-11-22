module

public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

/-! # The centre of a free algebra `k⟨X⟩` (`|X| ≥ 2`) is `k`

In the monoid algebra `k[FreeMonoid X]`, an element commuting with two distinct generators
`x ≠ y` is a scalar: if `w ≠ 1` were in its support, comparing the coefficient of `w x` in
`a · x = x · a` forces `w` to begin with `x`, and likewise with `y`.
-/

namespace DartLean

namespace FreeMonoidAlgebra

open MonoidAlgebra

variable {k α : Type*} [Semiring k]

theorem coeff_eq_zero_of_commute {x : α} {a : MonoidAlgebra k (FreeMonoid α)}
    (hx : a * single (FreeMonoid.of x) 1 = single (FreeMonoid.of x) 1 * a) {w : FreeMonoid α}
    (hw : a.coeff w ≠ 0) (hw1 : w ≠ 1) : (FreeMonoid.toList w).head? = some x := by
  have h1 : (a * single (FreeMonoid.of x) 1).coeff (w * FreeMonoid.of x) = a.coeff w := by
    rw [coeff_mul_single_eq_coeff_mul w (fun m' _ => mul_left_inj _), mul_one]
  have h2 : ∃ d, FreeMonoid.of x * d = w * FreeMonoid.of x := by
    by_contra h
    push Not at h
    rw [hx, coeff_single_mul_of_forall_mul_ne _ _ h] at h1
    exact hw h1.symm
  obtain ⟨d, hd⟩ := h2
  have hl := congrArg FreeMonoid.toList hd
  rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul, FreeMonoid.toList_of] at hl
  have hne : FreeMonoid.toList w ≠ [] := by
    intro h
    exact hw1 (FreeMonoid.ext (by rw [h, FreeMonoid.toList_one]))
  obtain ⟨c, t, hct⟩ := List.exists_cons_of_ne_nil hne
  rw [hct] at hl ⊢
  simp only [List.cons_append, List.cons.injEq] at hl
  simp [hl.1]

/-- An element of `k⟨X⟩` commuting with two distinct generators is a scalar. -/
theorem eq_single_one_of_commute {x y : α} (hxy : x ≠ y) {a : MonoidAlgebra k (FreeMonoid α)}
    (hx : a * single (FreeMonoid.of x) 1 = single (FreeMonoid.of x) 1 * a)
    (hy : a * single (FreeMonoid.of y) 1 = single (FreeMonoid.of y) 1 * a) :
    a = single 1 (a.coeff 1) := by
  classical
  refine MonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [h]
  · by_contra hw
    have h1 := coeff_eq_zero_of_commute hx hw (Ne.symm h)
    have h2 := coeff_eq_zero_of_commute hy hw (Ne.symm h)
    rw [h1] at h2
    exact hxy (Option.some.inj h2)

end FreeMonoidAlgebra

end DartLean
