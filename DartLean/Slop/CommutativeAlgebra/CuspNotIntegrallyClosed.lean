module

public import DartLean.Slop.CommutativeAlgebra.NormalAscent
public import Mathlib.RingTheory.FractionalIdeal.Operations

@[expose] public section

universe u

namespace DartLean

/-! # The cusp obstruction: `b/a` with `b² = a³`

A completely general packaging of the "a cusp is not normal" argument.  If a domain `A` contains
elements `a ≠ 0` and `b` with `b² = a³`, then `x = b/a` in `Frac A` satisfies `x² = a`, so `x` is
integral over `A`.  Consequently:

* if `A` is integrally closed then `x ∈ A`, i.e. `b = y·a` for some `y ∈ A`
  (`exists_mul_eq_of_isIntegrallyClosed`);
* hence if no `y ∈ A` satisfies `y·a = b`, then `A` is **not** integrally closed, and in
  particular (Auslander–Buchsbaum, via `IsRegularLocalRing.isIntegrallyClosed`) **not a regular
  local ring** (`not_isRegularLocalRing_of_cusp`).

The intended instance is `a = t²`, `b = t³` in a ring of the form `k[t², t³]`, localized anywhere:
`b/a = t` is the missing normalization.  This is what makes every closed point of DART's
`RING_000131` a singular point. -/

/-- A square root (in an `A`-algebra) of an element of `A` is integral over `A`. -/
theorem isIntegral_of_sq_eq_algebraMap {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]
    {x : K} {a : A} (h : x ^ 2 = algebraMap A K a) : IsIntegral A x := by
  refine ⟨Polynomial.X ^ 2 - Polynomial.C a, Polynomial.monic_X_pow_sub_C a two_ne_zero, ?_⟩
  simp [h]

/-- **If `b² = a³` with `a ≠ 0` in an integrally closed domain, then `a ∣ b`.**

`x = b/a` in the fraction field satisfies `x² = a`, hence is integral, hence lies in `A`. -/
theorem exists_mul_eq_of_isIntegrallyClosed {A : Type u} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] {a b : A} (ha : a ≠ 0) (hb : b ^ 2 = a ^ 3) : ∃ y : A, y * a = b := by
  let K := FractionRing A
  have ha' : algebraMap A K a ≠ 0 := fun h => ha (IsFractionRing.to_map_eq_zero_iff.mp h)
  set x : K := algebraMap A K b / algebraMap A K a with hx
  have hx2 : x ^ 2 = algebraMap A K a := by
    rw [hx, div_pow, div_eq_iff (pow_ne_zero 2 ha'), ← map_pow, hb]
    push_cast
    ring
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp (isIntegral_of_sq_eq_algebraMap hx2)
  refine ⟨y, ?_⟩
  have : algebraMap A K (y * a) = algebraMap A K b := by
    rw [map_mul, hy, hx, div_mul_cancel₀ _ ha']
  exact IsFractionRing.injective A K this

/-- **A "cusp" obstructs regularity.**  A domain containing `a ≠ 0` and `b` with `b² = a³` but
with no `y` satisfying `y·a = b` is not a regular local ring: a regular local ring is integrally
closed (Auslander–Buchsbaum), and an integrally closed domain would have to contain `b/a`. -/
theorem not_isRegularLocalRing_of_cusp {A : Type u} [CommRing A] [IsDomain A] {a b : A}
    (ha : a ≠ 0) (hb : b ^ 2 = a ^ 3) (h : ∀ y : A, y * a ≠ b) : ¬ IsRegularLocalRing A := by
  intro hreg
  have : IsIntegrallyClosed A := IsRegularLocalRing.isIntegrallyClosed A
  obtain ⟨y, hy⟩ := exists_mul_eq_of_isIntegrallyClosed ha hb
  exact h y hy

/-- **A domain with a cusp behind every denominator is not N-1.**

Suppose that for *every* nonzero `a : R` there are `p, q : R` with `q ≠ 0`, `p² = q³` and
`a·p ∉ R·q` (i.e. `a · (p/q) ∉ R`).  Then the integral closure `C` of `R` in `Frac R` is not a
finite `R`-module.

Indeed a finite `C` is a finitely generated `R`-submodule of `Frac R`, hence a *fractional*
ideal (`FractionalIdeal.isFractional_of_fg`): there is a single `a ∈ R⁰` with `a·C ⊆ R`.  But
`p/q` is a square root of `q`, hence lies in `C`, so `a·(p/q) ∈ R` — contradicting the
hypothesis at that `a`.

This is exactly the shape in which DART's `RING_000131` fails N-1: the cusp `xᵢ³/xᵢ²` can be
chosen *after* seeing the denominator `a`, by taking any variable `xᵢ` not dividing `a`'s
numerator.  Note that no identification of the full integral closure is needed. -/
theorem not_moduleFinite_integralClosure_of_forall_cusp (R : Type u) [CommRing R] [IsDomain R]
    (h : ∀ a : R, a ≠ 0 → ∃ p q : R, q ≠ 0 ∧ p ^ 2 = q ^ 3 ∧ ∀ r : R, a * p ≠ r * q) :
    ¬ Module.Finite R (integralClosure R (FractionRing R)) := by
  intro hfin
  have hfg : (Subalgebra.toSubmodule (integralClosure R (FractionRing R))).FG :=
    Module.Finite.iff_fg.mp hfin
  obtain ⟨a, ha, hint⟩ :=
    FractionalIdeal.isFractional_of_fg (S := nonZeroDivisors R) (P := FractionRing R) hfg
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  obtain ⟨p, q, hq0, hpq, hno⟩ := h a ha0
  have hq' : algebraMap R (FractionRing R) q ≠ 0 := fun hc =>
    hq0 (IsFractionRing.to_map_eq_zero_iff.mp hc)
  have hx2 : (algebraMap R (FractionRing R) p / algebraMap R (FractionRing R) q) ^ 2
      = algebraMap R (FractionRing R) q := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hq'), ← map_pow, hpq]
    push_cast
    ring
  have hxC : algebraMap R (FractionRing R) p / algebraMap R (FractionRing R) q
      ∈ Subalgebra.toSubmodule (integralClosure R (FractionRing R)) :=
    isIntegral_of_sq_eq_algebraMap hx2
  obtain ⟨r, hr⟩ := hint _ hxC
  refine hno r (IsFractionRing.injective R (FractionRing R) ?_)
  rw [Algebra.smul_def] at hr
  rw [map_mul, map_mul, hr, mul_assoc, div_mul_cancel₀ _ hq']

end DartLean
