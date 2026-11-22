module

public import Mathlib.Algebra.Module.Injective

@[expose] public section

universe u

namespace DartLean

/-! # A one-element refuter for self-injectivity

Let `R` be a ring and `a : R` an element that is **left regular** (`x * a = 0 → x = 0`) but not
**right invertible** (`a * c ≠ 1` for every `c`).  Then `_R R` is not injective.

The witness is as short as it can be: right multiplication by `a`,
`f = LinearMap.toSpanSingleton R R a : R →ₗ[R] R`, `x ↦ x * a`, is an injective map of *left*
`R`-modules precisely because `a` is left regular, and lifting the identity along it would give
`h : R →ₗ[R] R` with `h (x * a) = x`.  Any such `h` is right multiplication by `h 1`, so
`a * h 1 = h a = 1` — `a` is right invertible after all.

No submodule and no instance of Baer's criterion is needed, which is what makes this the cheapest
available refutation of `PROP_000080` for a concrete ring: one has only to exhibit an `a`.

Both halves of `PROP_000080` for a ring are covered, since the right-hand statement
`P_80.right R = Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ` is the same lemma applied in `Rᵐᵒᵖ`; the mirrored
form `not_module_injective_op_of_rightRegular` below spells out the `R`-side hypotheses (`a` right
regular, not left invertible) so that no `MulOpposite` arithmetic is needed at the call site. -/

/-- **A left-regular, non-right-invertible element refutes left self-injectivity.** -/
theorem not_module_injective_of_leftRegular {R : Type u} [Ring R] (a : R)
    (hreg : ∀ x : R, x * a = 0 → x = 0) (hinv : ∀ c : R, a * c ≠ 1) :
    ¬ Module.Injective R R := by
  intro hinj
  have hf : Function.Injective (LinearMap.toSpanSingleton R R a) := by
    intro x y hxy
    have h : (x - y) * a = 0 := by
      simp only [LinearMap.toSpanSingleton_apply, smul_eq_mul] at hxy
      rw [sub_mul, hxy, sub_self]
    exact sub_eq_zero.mp (hreg _ h)
  obtain ⟨h, hh⟩ := hinj.out (LinearMap.toSpanSingleton R R a) hf LinearMap.id
  have h1 : h a = 1 := by
    have := hh 1
    simpa using this
  have h2 : h a = a * h 1 := by
    have := h.map_smul a (1 : R)
    simpa [smul_eq_mul] using this
  exact hinv (h 1) (h2 ▸ h1)

/-- **The mirror**: a right-regular, non-left-invertible element of `R` refutes *right*
self-injectivity, i.e. `Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`. -/
theorem not_module_injective_op_of_rightRegular {R : Type u} [Ring R] (a : R)
    (hreg : ∀ x : R, a * x = 0 → x = 0) (hinv : ∀ c : R, c * a ≠ 1) :
    ¬ Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ := by
  refine not_module_injective_of_leftRegular (MulOpposite.op a) (fun x hx => ?_) (fun c hc => ?_)
  · have : a * x.unop = 0 := congrArg MulOpposite.unop hx
    exact MulOpposite.unop_injective (hreg _ this)
  · exact hinv c.unop (congrArg MulOpposite.unop hc)

end DartLean
