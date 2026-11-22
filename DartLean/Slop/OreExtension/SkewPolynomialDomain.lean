module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import Mathlib.Data.Finset.NatAntidiagonal

@[expose] public section

namespace DartLean

open Finset Multiplicative SkewPolynomial

/-! # Skew polynomials: the coefficient-of-a-product formula, and `NoZeroDivisors`

Mathlib's `Mathlib/Algebra/SkewPolynomial/Basic.lean` sets up `SkewPolynomial R =
SkewMonoidAlgebra R (Multiplicative ℕ)` but stops short of a degree/order theory: it has no
`coeff_mul`, no `NoZeroDivisors`, and no division algorithm.  This file supplies the two pieces
that need no degree bookkeeping — the antidiagonal formula for `coeff (f * g)` and, from the
**lowest** nonvanishing coefficients, the fact that `R[Y; φ]` is a domain when `R` is and `φ` is
injective.  (Working with lowest rather than highest coefficients avoids having to define a
degree function at all: `ord` is `Nat.find`.)

Multiplication in `SkewPolynomial R` is `Y · r = φ(r) · Y`, so
`coeff (f * g) n = ∑_{i+j=n} coeff f i · φ^i (coeff g j)`.
-/

namespace SkewPolynomial

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-- The antidiagonal, transported to `Multiplicative ℕ × Multiplicative ℕ`. -/
private def multAntidiagonal (n : ℕ) : Finset (Multiplicative ℕ × Multiplicative ℕ) :=
  (Finset.antidiagonal n).map (Multiplicative.ofAdd.prodCongr Multiplicative.ofAdd).toEmbedding

private theorem mem_multAntidiagonal {n : ℕ} {p : Multiplicative ℕ × Multiplicative ℕ} :
    p ∈ multAntidiagonal n ↔ p.1 * p.2 = ofAdd n := by
  rw [multAntidiagonal, Finset.mem_map_equiv]
  rw [Finset.mem_antidiagonal]
  constructor
  · intro h
    exact Multiplicative.toAdd.injective h
  · intro h
    exact Multiplicative.toAdd.injective h

/-- The coefficients of a product of skew polynomials: `Y · r = φ(r) · Y` gives
`coeff (f * g) n = ∑_{i+j=n} (coeff f i) · φ^i (coeff g j)`. -/
theorem coeff_mul (f g : SkewPolynomial R) (n : ℕ) :
    (f * g).coeff n = ∑ ij ∈ antidiagonal n, f.coeff ij.1 * (⇑(φ : R →+* R))^[ij.1] (g.coeff ij.2) := by
  have h := SkewMonoidAlgebra.coeff_mul_antidiagonal_of_finset f g (ofAdd n)
    (multAntidiagonal n) (fun {p} => mem_multAntidiagonal)
  rw [show (f * g).coeff n = SkewMonoidAlgebra.coeff (f * g) (ofAdd n) from rfl, h,
    multAntidiagonal, Finset.sum_map]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [φ_iterate_apply]
  rfl

/-- The lowest nonvanishing coefficient of a product. -/
theorem coeff_add_ord_mul {f g : SkewPolynomial R} {a b : ℕ}
    (hfa : ∀ i < a, f.coeff i = 0) (hgb : ∀ j < b, g.coeff j = 0) :
    (f * g).coeff (a + b) = f.coeff a * (⇑(φ : R →+* R))^[a] (g.coeff b) := by
  rw [coeff_mul, Finset.sum_eq_single (a, b)]
  · rintro ⟨i, j⟩ hij hne
    simp only [Finset.mem_antidiagonal] at hij
    rcases lt_trichotomy i a with hi | rfl | hi
    · simp [hfa i hi]
    · exact absurd (by simp only [Prod.mk.injEq, true_and]; omega) hne
    · have hj : j < b := by omega
      simp [hgb j hj]
  · intro hmem
    exact absurd ((Finset.mem_antidiagonal (a := (a, b))).mpr rfl) hmem

omit [MulSemiringAction (Multiplicative ℕ) R] in
theorem exists_coeff_ne_zero {f : SkewPolynomial R} (hf : f ≠ 0) : ∃ n : ℕ, f.coeff n ≠ 0 := by
  by_contra hcon
  exact hf (SkewPolynomial.ext fun n => by simpa using not_not.mp (not_exists.mp hcon n))

/-- If `R` has no zero divisors and the twisting endomorphism `φ` is injective, then neither has
`R[Y; φ]`.  (Injectivity is automatic when `R` is a division ring.) -/
theorem noZeroDivisors_of_injective [NoZeroDivisors R]
    (hφ : Function.Injective (φ : R →+* R)) : NoZeroDivisors (SkewPolynomial R) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} hfg := by
    classical
    by_contra hcon
    have hf : f ≠ 0 := fun h => hcon (Or.inl h)
    have hg : g ≠ 0 := fun h => hcon (Or.inr h)
    have hfe := exists_coeff_ne_zero hf
    have hge := exists_coeff_ne_zero hg
    have key := coeff_add_ord_mul (f := f) (g := g) (a := Nat.find hfe) (b := Nat.find hge)
      (fun i hi => by simpa using Nat.find_min hfe hi)
      (fun j hj => by simpa using Nat.find_min hge hj)
    rw [hfg, SkewPolynomial.coeff_zero] at key
    rcases mul_eq_zero.mp key.symm with h | h
    · exact Nat.find_spec hfe h
    · exact Nat.find_spec hge (hφ.iterate (Nat.find hfe) (by simpa using h))

theorem isDomain_of_injective [IsDomain R] (hφ : Function.Injective (φ : R →+* R)) :
    IsDomain (SkewPolynomial R) :=
  letI := noZeroDivisors_of_injective (R := R) hφ
  NoZeroDivisors.to_isDomain _

end SkewPolynomial

end DartLean
