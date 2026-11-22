module

public import Mathlib.FieldTheory.Separable

@[expose] public section

namespace DartLean

/-!
# Substituting `X ↦ X^d` preserves separability away from the origin

Over a field in which `d` is invertible, `expand K d p = p(X^d)` is separable as soon as `p` is
separable and `p(0) ≠ 0`.  (Both hypotheses are needed: `expand K p` in characteristic `p` kills
separability, and `expand K d X = X^d` is not separable.)

Geometrically: the `d`-th roots of the `d` distinct nonzero roots of `p` are `d·deg p` distinct
points.  Mathlib has the characteristic-`p` half of this story (`Polynomial.expand_contract`,
`isUnit_or_eq_zero_of_separable_expand`) but not this, the *tame* half.

The intended use is **ramification**: in `k[t, t⁻¹] ⊆ k[s, s⁻¹]`, `t = s^d`, an irreducible `p(t)`
stays squarefree, so every prime of the smaller ring is unramified in the larger one.  That is
what makes `k[ℚ]` (`RING_000117`, `k` of characteristic zero) an *almost Dedekind* domain, and
what fails in characteristic `p`.
-/

open Polynomial

/-- Bézout witness: a polynomial with nonzero constant term is coprime to `X`. -/
theorem isCoprime_X_of_coeff_zero_ne_zero {K : Type*} [Field K] {q : K[X]} (h : q.coeff 0 ≠ 0) :
    IsCoprime q (X : K[X]) := by
  have hkey : q - X * q.divX = C (q.coeff 0) := by linear_combination - X_mul_divX_add q
  refine ⟨C (q.coeff 0)⁻¹, -(C (q.coeff 0)⁻¹ * q.divX), ?_⟩
  have hring : C (q.coeff 0)⁻¹ * q + -(C (q.coeff 0)⁻¹ * q.divX) * X
      = C (q.coeff 0)⁻¹ * (q - X * q.divX) := by ring
  rw [hring, hkey, ← C_mul, inv_mul_cancel₀ h, C_1]

/-- **`p(X^d)` is separable** when `p` is separable, `p(0) ≠ 0`, and `d` is invertible in `K`. -/
theorem separable_expand {K : Type*} [Field K] {p : K[X]} (hp : p.Separable)
    (h0 : p.coeff 0 ≠ 0) {d : ℕ} (hd : (d : K) ≠ 0) :
    (Polynomial.expand K d p).Separable := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero fun h ↦ hd (by simp [h])
  -- coprimality with `p'(X^d)`, transported along the ring map `expand K d`
  have h1 : IsCoprime (expand K d p) (expand K d (derivative p)) :=
    IsCoprime.map (show IsCoprime p (derivative p) from hp) (expand K d : K[X] →+* K[X])
  have hc0 : (expand K d p).coeff 0 ≠ 0 := by
    rw [coeff_expand hd0]
    simpa using h0
  have hX : IsCoprime (expand K d p) (X : K[X]) := isCoprime_X_of_coeff_zero_ne_zero hc0
  have hdunit : IsUnit ((d : K[X])) := by
    rw [← map_natCast (C : K →+* K[X]) d]
    exact (Polynomial.isUnit_C).2 (isUnit_iff_ne_zero.2 hd)
  change IsCoprime (expand K d p) (derivative (expand K d p))
  rw [derivative_expand]
  refine h1.mul_right ?_
  rw [isCoprime_mul_unit_left_right hdunit]
  exact hX.pow_right

end DartLean
