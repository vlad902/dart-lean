module

public import DartLean.Slop.Distributive.ArithmeticalCriterion
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

universe u

namespace DartLean

open Polynomial

/-! # A nonzero square-zero element kills arithmeticity of `R[X]` and `R⟦X⟧`

If a commutative ring `R` has `c ≠ 0` with `c² = 0`, then neither `R[X]` nor `R⟦X⟧` is
**arithmetical**.  The proof is three coefficient extractions from the elementwise criterion
(`ArithCriterion`, `DartLean/Slop/Distributive/ArithmeticalCriterion.lean`) applied to the pair `a = X`,
`b = c`:

* `s·c = u·X` at degree `0` gives `s₀ c = 0`;
* `t·X = v·c` at degree `1` gives `t₀ = v₁ c`;
* `s + t = 1` at degree `0` gives `s₀ + t₀ = 1`,

whence `c = s₀ c + t₀ c = 0 + v₁ c² = 0`, a contradiction.  Equivalently: the ideals `(X)` and
`(c)` of `R[X]` are incomparable in a way that no localization can repair.

This is the cheap route to `MP_12`/`MP_14` for any property whose predicate supplies a nonzero
square-zero element together with arithmeticity — `PROP_000159` itself, and `PROP_000167`
(torch) / `PROP_000175` (?-ring), whose nonzero minimal prime `P` satisfies `P² = ⊥`. -/

/-- **`R[X]` is not arithmetical** when `R` has a nonzero element of square zero. -/
theorem not_arithCriterion_polynomial {R : Type u} [CommRing R] {c : R} (hc0 : c ≠ 0)
    (hc2 : c * c = 0) : ¬ ArithCriterion R[X] := by
  intro h
  obtain ⟨s, t, u, v, hst, hsb, hta⟩ := h X (C c)
  have h1 : s.coeff 0 * c = 0 := by
    have := congrArg (fun p => p.coeff 0) hsb
    simpa using this
  have h2 : t.coeff 0 = v.coeff 1 * c := by
    have := congrArg (fun p => p.coeff 1) hta
    simpa using this
  have h3 : s.coeff 0 + t.coeff 0 = 1 := by
    have := congrArg (fun p => p.coeff 0) hst
    simpa using this
  refine hc0 ?_
  calc c = (s.coeff 0 + t.coeff 0) * c := by rw [h3, one_mul]
    _ = s.coeff 0 * c + t.coeff 0 * c := by ring
    _ = 0 := by rw [h1, h2, mul_assoc, hc2, mul_zero, add_zero]

open PowerSeries in
/-- **`R⟦X⟧` is not arithmetical** when `R` has a nonzero element of square zero. -/
theorem not_arithCriterion_powerSeries {R : Type u} [CommRing R] {c : R} (hc0 : c ≠ 0)
    (hc2 : c * c = 0) : ¬ ArithCriterion R⟦X⟧ := by
  intro h
  obtain ⟨s, t, u, v, hst, hsb, hta⟩ := h PowerSeries.X (PowerSeries.C c)
  have h1 : PowerSeries.coeff 0 s * c = 0 := by
    have := congrArg (fun p => PowerSeries.coeff 0 p) hsb
    simpa using this
  have h2 : PowerSeries.coeff 0 t = PowerSeries.coeff 1 v * c := by
    have := congrArg (fun p => PowerSeries.coeff 1 p) hta
    simpa using this
  have h3 : PowerSeries.coeff 0 s + PowerSeries.coeff 0 t = 1 := by
    have := congrArg (fun p => PowerSeries.coeff 0 p) hst
    simpa using this
  refine hc0 ?_
  calc c = (PowerSeries.coeff 0 s + PowerSeries.coeff 0 t) * c := by rw [h3, one_mul]
    _ = PowerSeries.coeff 0 s * c + PowerSeries.coeff 0 t * c := by ring
    _ = 0 := by rw [h1, h2, mul_assoc, hc2, mul_zero, add_zero]

end DartLean
