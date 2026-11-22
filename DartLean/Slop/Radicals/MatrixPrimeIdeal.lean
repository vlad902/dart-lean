module

public import Mathlib.LinearAlgebra.Matrix.Ideal

@[expose] public section

universe u

namespace DartLean

/-! # Prime and semiprime two-sided ideals of a matrix ring

The classical fact that `Mₙ(R)` is prime (resp. semiprime) exactly when `R` is
(Lam, *A First Course in Noncommutative Rings*, GTM 131, §10, Exercises 10.6–10.7; McConnell–Robson,
*Noncommutative Noetherian Rings*, §1.1/§1.3), in the sharper *ideal-relative* form actually needed
for DART's "fully prime"/"fully semiprime" properties `P_17`/`P_16`:

* `MatrixPrimeIdeal.semiprime_matrix` — if `I` is a semiprime two-sided ideal of `R`
  (`a R a ⊆ I → a ∈ I`) then `Mₙ(I)` is a semiprime two-sided ideal of `Mₙ(R)`;
* `MatrixPrimeIdeal.prime_matrix` — likewise for prime (`a R b ⊆ I → a ∈ I ∨ b ∈ I`).

Both are one-step arguments once one knows the entry formula
`(A · x·E_{jk} · B) i l = A i j * x * B k l` (`MatrixPrimeIdeal.mul_single_mul_apply`), which is
Mathlib's `Matrix.single_mul_mul_single` in disguise: feeding the matrix unit `x·E_{jk}` into the
hypothesis reads off *all* products of entries at once.

Combined with `MatrixPrimeIdeal.exists_eq_matrix` — every two-sided ideal of `Mₙ(R)` is `Mₙ(I)` for
a unique `I`, and is proper exactly when `I` is, by Mathlib's order isomorphism
`TwoSidedIdeal.orderIsoMatrix` — these give `MP_2` (hence, with `MP_8`, `MP_1`) for `P_16`/`P_17`
with no quotient-ring gymnastics at all.
-/

namespace MatrixPrimeIdeal

open Matrix

variable {R : Type u} [Ring R] {n : Type*} [Fintype n]

/-- The entry formula that drives everything here: sandwiching the matrix unit `x · E_{j k}`
between `A` and `B` reads off the product `A i j * x * B k l` at position `(i, l)`. -/
theorem mul_single_mul_apply [DecidableEq n] (A B : Matrix n n R) (j k : n) (x : R) (i l : n) :
    (A * Matrix.single j k x * B) i l = A i j * x * B k l := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, mul_assoc]

/-- **Semiprimeness passes to matrix rings, ideal-relatively.**

If `I` is semiprime in the elementwise sense `a R a ⊆ I → a ∈ I`, then so is `Mₙ(I)` in `Mₙ(R)`.

Given `A` with `A · Mₙ(R) · A ⊆ Mₙ(I)`, fix `i j` and feed `X = x · E_{j i}`; the `(i, j)` entry of
`A X A` is `A i j * x * A i j`, so `A i j` is killed by semiprimeness of `I`. -/
theorem semiprime_matrix (I : TwoSidedIdeal R)
    (h : ∀ a : R, (∀ r : R, a * r * a ∈ I) → a ∈ I) (A : Matrix n n R)
    (hA : ∀ X : Matrix n n R, A * X * A ∈ I.matrix n) : A ∈ I.matrix n := by
  classical
  rw [TwoSidedIdeal.mem_matrix]
  intro i j
  refine h (A i j) fun x ↦ ?_
  have := (TwoSidedIdeal.mem_matrix _ _ _).mp (hA (Matrix.single j i x)) i j
  rwa [mul_single_mul_apply] at this

/-- **Primeness passes to matrix rings, ideal-relatively.**

If `I` is prime in the elementwise sense `a R b ⊆ I → a ∈ I ∨ b ∈ I`, then so is `Mₙ(I)` in
`Mₙ(R)`.

Given `A`, `B` with `A · Mₙ(R) · B ⊆ Mₙ(I)`, the matrix units give `A i j * x * B k l ∈ I` for all
indices and all `x`. If `A ∉ Mₙ(I)`, pick an entry `A i₀ j₀ ∉ I`; primeness of `I` then forces
every entry of `B` into `I`. -/
theorem prime_matrix (I : TwoSidedIdeal R)
    (h : ∀ a b : R, (∀ r : R, a * r * b ∈ I) → a ∈ I ∨ b ∈ I) (A B : Matrix n n R)
    (hAB : ∀ X : Matrix n n R, A * X * B ∈ I.matrix n) :
    A ∈ I.matrix n ∨ B ∈ I.matrix n := by
  classical
  by_cases hA : A ∈ I.matrix n
  · exact Or.inl hA
  refine Or.inr ?_
  rw [TwoSidedIdeal.mem_matrix] at hA ⊢
  push Not at hA
  obtain ⟨i₀, j₀, hij⟩ := hA
  intro k l
  refine (h (A i₀ j₀) (B k l) fun x ↦ ?_).resolve_left hij
  have := (TwoSidedIdeal.mem_matrix _ _ _).mp (hAB (Matrix.single j₀ k x)) i₀ l
  rwa [mul_single_mul_apply] at this

/-- Every two-sided ideal of `Mₙ(R)` is `Mₙ(I)` for some `I`, and it is proper exactly when `I` is.

Immediate from Mathlib's `TwoSidedIdeal.equivMatrix` plus `TwoSidedIdeal.matrix_top`; only the
`→` direction of properness is packaged, since that is the one `MP_2` consumes. -/
theorem exists_eq_matrix [Nonempty n] (J : TwoSidedIdeal (Matrix n n R)) :
    ∃ I : TwoSidedIdeal R, J = I.matrix n ∧ (J ≠ ⊤ → I ≠ ⊤) := by
  classical
  have key : (TwoSidedIdeal.equivMatrix.symm J).matrix n = J := by
    rw [← TwoSidedIdeal.equivMatrix_apply]
    exact TwoSidedIdeal.equivMatrix.apply_symm_apply J
  refine ⟨TwoSidedIdeal.equivMatrix.symm J, key.symm, fun hJ hI ↦ hJ ?_⟩
  rw [← key, hI, TwoSidedIdeal.matrix_top]

end MatrixPrimeIdeal

end DartLean
