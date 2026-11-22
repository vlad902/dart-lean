module

public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public section

universe u

namespace DartLean

open Polynomial PowerSeries

/-! # Idempotents of `R[X]` and `R⟦X⟧` are controlled by their constant coefficient

For an **arbitrary** (possibly noncommutative) ring `R`, an idempotent of `R[X]` or of `R⟦X⟧`
whose constant coefficient is `0` is itself `0`.  The proof is a two-line strong induction on the
coefficient index: writing `f = f * f` and reading off `coeff n`, every term `coeff i f * coeff j f`
of the convolution has either `i < n` (killed by the induction hypothesis) or `i = n, j = 0`
(killed by the hypothesis on the constant coefficient).

Note this is *not* the (false) statement "every idempotent of `R[X]` is constant": in
`M₂(k)[X] = M₂(k[X])` the matrix `!![1, X; 0, 0]` is a non-constant idempotent.  What is true is
that the ring hom `constantCoeff` is *injective on the fibre over `0`*, and that is exactly what
all the idempotent-flavoured `MP_12`/`MP_14` cells need: with `e₀ := constantCoeff f` idempotent
in `R`, `f = 0 ↔ e₀ = 0` and `f = 1 ↔ e₀ = 1` (apply the lemma to `1 - f`).

This single fact closes **eight** `MP_12`/`MP_14` cells: `P_37` (strongly connected), `P_38`
(directly irreducible), `P_39` (orthogonally finite) and `P_41` (Dedekind finite) — for `P_41` via
the idempotent `g * f` produced by a one-sided inverse pair `f * g = 1`.

`MP_12`/`MP_14` infrastructure. -/

variable {R : Type u} [Ring R]

/-! ### Polynomials -/

/-- **An idempotent of `R[X]` with zero constant coefficient is zero**, for any ring `R`. -/
theorem polynomial_eq_zero_of_isIdempotentElem {f : R[X]} (hf : IsIdempotentElem f)
    (h0 : f.coeff 0 = 0) : f = 0 := by
  have key : ∀ n, f.coeff n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn : f.coeff n = (f * f).coeff n := by rw [hf.eq]
      rw [hn, Polynomial.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases Nat.lt_or_ge p.1 n with h | h
      · rw [ih p.1 h, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, h0, mul_zero]
  exact AddMonoidAlgebra.ext <| Finsupp.ext fun n => by simpa using key n

/-- If `f : R[X]` is idempotent and `1 - f` has zero constant coefficient then `f = 1`. -/
theorem polynomial_eq_one_of_isIdempotentElem {f : R[X]} (hf : IsIdempotentElem f)
    (h1 : f.coeff 0 = 1) : f = 1 := by
  have h : IsIdempotentElem (1 - f) := hf.one_sub
  have h0 : (1 - f).coeff 0 = 0 := by
    simp [h1]
  exact (sub_eq_zero.mp (polynomial_eq_zero_of_isIdempotentElem h h0)).symm

/-- **The trivial-idempotent transfer for `R[X]`.**  If the constant coefficient of an idempotent
`f : R[X]` is `0` or `1`, then `f` is `0` or `1`. -/
theorem polynomial_eq_zero_or_one_of_isIdempotentElem {f : R[X]} (hf : IsIdempotentElem f)
    (h : f.coeff 0 = 0 ∨ f.coeff 0 = 1) : f = 0 ∨ f = 1 :=
  h.imp (polynomial_eq_zero_of_isIdempotentElem hf) (polynomial_eq_one_of_isIdempotentElem hf)

/-! ### Power series -/

/-- **An idempotent of `R⟦X⟧` with zero constant coefficient is zero**, for any ring `R`. -/
theorem powerSeries_eq_zero_of_isIdempotentElem {f : R⟦X⟧} (hf : IsIdempotentElem f)
    (h0 : PowerSeries.constantCoeff f = 0) : f = 0 := by
  have key : ∀ n, coeff n f = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hn : coeff n f = coeff n (f * f) := by rw [hf.eq]
      rw [hn, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      rcases Nat.lt_or_ge p.1 n with h | h
      · rw [ih p.1 h, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, mul_zero]
  exact PowerSeries.ext fun n => by simpa using key n

/-- If `f : R⟦X⟧` is idempotent and its constant coefficient is `1` then `f = 1`. -/
theorem powerSeries_eq_one_of_isIdempotentElem {f : R⟦X⟧} (hf : IsIdempotentElem f)
    (h1 : PowerSeries.constantCoeff f = 1) : f = 1 := by
  have h : IsIdempotentElem (1 - f) := hf.one_sub
  have h0 : PowerSeries.constantCoeff (1 - f) = 0 := by simp [h1]
  exact (sub_eq_zero.mp (powerSeries_eq_zero_of_isIdempotentElem h h0)).symm

/-- **The trivial-idempotent transfer for `R⟦X⟧`.** -/
theorem powerSeries_eq_zero_or_one_of_isIdempotentElem {f : R⟦X⟧} (hf : IsIdempotentElem f)
    (h : PowerSeries.constantCoeff f = 0 ∨ PowerSeries.constantCoeff f = 1) : f = 0 ∨ f = 1 :=
  h.imp (powerSeries_eq_zero_of_isIdempotentElem hf) (powerSeries_eq_one_of_isIdempotentElem hf)

end DartLean
