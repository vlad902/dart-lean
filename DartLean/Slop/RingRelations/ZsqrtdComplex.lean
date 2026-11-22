module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Tactic.Positivity.Finset

/-!
# `ℤ√(-5) ↪ ℂ`

The embedding of `Zsqrtd (-5)` (`RING_000077`, `ℤ[√-5]`) into `ℂ` sending `sqrtd ↦ i√5`, built from
Mathlib's generic `Zsqrtd.lift`/`Zsqrtd.lift_injective` (the same machinery behind
`GaussianInt.toComplex`, which is specific to `d = -1`). Used by `RR_4` (`ℤ[√-5] ⊆ ℂ`) and `RR_41`
(`ℤ[√-5] ⊆` the algebraic integers).
-/

@[expose] public section

namespace DartLean

/-- `i√5 ∈ ℂ`, a square root of `-5`. -/
noncomputable def negFiveSqrt : ℂ := Complex.I * Real.sqrt 5

theorem negFiveSqrt_sq : negFiveSqrt * negFiveSqrt = ((-5 : ℤ) : ℂ) := by
  have h5 : (Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ) = ((5 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  unfold negFiveSqrt
  rw [show Complex.I * (Real.sqrt 5 : ℂ) * (Complex.I * (Real.sqrt 5 : ℂ))
      = (Complex.I * Complex.I) * ((Real.sqrt 5 : ℂ) * (Real.sqrt 5 : ℂ)) from by ring,
    Complex.I_mul_I, h5]
  push_cast
  ring

/-- The embedding `ℤ[√-5] ↪ ℂ`, `√-5 ↦ i√5`. -/
noncomputable def zsqrtdNegFiveToComplex : Zsqrtd (-5) →+* ℂ :=
  Zsqrtd.lift ⟨negFiveSqrt, negFiveSqrt_sq⟩

theorem zsqrtdNegFiveToComplex_injective : Function.Injective zsqrtdNegFiveToComplex :=
  Zsqrtd.lift_injective ⟨negFiveSqrt, negFiveSqrt_sq⟩
    (fun n hn => by nlinarith [mul_self_nonneg n])

end DartLean
