module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Coeff

@[expose] public section

namespace DartLean

open Polynomial

/-! # Connected `ℕ`-gradings, packaged as a coaction

Mathlib's `GradedAlgebra` machinery is commutative-only and, in any case, requires exhibiting a
direct-sum decomposition.  For a ring presented as `k⟨X⟩/(homogeneous relations)` — DART has a
whole family of them (`RING_000022`, `RING_000112`, `RING_000163`, …) — there is a much cheaper
package carrying everything such a presentation actually gives you:

> the **coaction** `ψ : R →ₐ[k] R[u]` sending each generator `v` to `v·u`.

`ψ` is well defined *exactly* when every defining relation is homogeneous (a sum of monomials of
one word length), because that is what makes each relation collapse under `v ↦ v·u`.  A monomial
of word length `n` then goes to (itself)`·uⁿ`, so

* `dg n a := (ψ a).coeff n` is the grade-`n` component of `a`, with no decomposition in sight;
* evaluating `u = 1` retracts `ψ`, so `a` is determined by its components;
* `dg 0 = algebraMap ∘ ε` for the augmentation `ε` killing every generator — the "grade `0` is
  just the base ring" input, which for a presentation is proved by induction over the free
  algebra.

Those last two facts are the two fields `evalOne_psi` / `psi_coeff_zero` of `Coaction` below; the
rest of this file is what they buy.  See `DartLean/Slop/Rings/R_163/P_156.lean` for the worked
example this was extracted from, and `Rings/R_112/Def.lean` / `Rings/R_22/Properties.lean` for the two
consumers of the idempotent theorem.
-/

/-- Evaluation at `u = 1` of a polynomial over a possibly noncommutative ring: `1` is central, so
this is a `RingHom`. -/
noncomputable def evalOne (R : Type*) [Ring R] : Polynomial R →+* R :=
  Polynomial.eval₂RingHom' (RingHom.id R) 1 fun a => Commute.one_right a

@[simp] theorem evalOne_C {R : Type*} [Ring R] (a : R) : evalOne R (Polynomial.C a) = a := by
  simp [evalOne, Polynomial.eval₂RingHom']

@[simp] theorem evalOne_monomial {R : Type*} [Ring R] (n : ℕ) (a : R) :
    evalOne R (Polynomial.monomial n a) = a := by
  simp [evalOne, Polynomial.eval₂RingHom']

/-- A **connected `ℕ`-grading of `R` over `k`, in coaction form**.

`psi` is the coaction `v ↦ v·u` of the grading, `eps` the augmentation onto the degree-`0` part
`k` and `incl` its inclusion back into `R`; `evalOne_psi` says that setting `u = 1` recovers `a`
(so `a` is determined by its graded components) and `psi_coeff_zero` says the degree-`0`
component of `a` is `ε a`.

Everything is phrased with `RingHom`s rather than `k`-`AlgHom`s: over `k = ℤ` the target
`Polynomial R` carries two `Algebra ℤ` instances (`Ring.toIntAlgebra` and
`Polynomial.algebraOfAlgebra`), which makes `AlgHom`s into it awkward to elaborate. -/
structure Coaction (k : Type*) (R : Type*) [CommRing k] [Ring R] where
  /-- The coaction `ψ : R → R[u]` of the grading, `v ↦ v·u` on generators. -/
  psi : R →+* Polynomial R
  /-- The augmentation onto the degree-`0` part. -/
  eps : R →+* k
  /-- The degree-`0` part, back inside `R`. -/
  incl : k →+* R
  /-- Setting `u = 1` retracts `ψ`. -/
  evalOne_psi : ∀ a : R, evalOne R (psi a) = a
  /-- The grading is *connected*: the degree-`0` component is the augmentation. -/
  psi_coeff_zero : ∀ a : R, (psi a).coeff 0 = incl (eps a)

namespace Coaction

variable {k R : Type*} [CommRing k] [Ring R] (G : Coaction k R)

/-- The grade-`n` component of `a`, read off from the coaction. -/
noncomputable def dg (n : ℕ) (a : R) : R := (G.psi a).coeff n

@[simp] theorem dg_zero (n : ℕ) : G.dg n 0 = 0 := by simp [dg]

theorem dg_add (n : ℕ) (a b : R) : G.dg n (a + b) = G.dg n a + G.dg n b := by simp [dg]

theorem dg_sub (n : ℕ) (a b : R) : G.dg n (a - b) = G.dg n a - G.dg n b := by simp [dg]

theorem dg_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → R) :
    G.dg n (∑ i ∈ s, f i) = ∑ i ∈ s, G.dg n (f i) := by
  simp [dg, map_sum]

theorem dg_mul (n : ℕ) (a b : R) :
    G.dg n (a * b) = ∑ p ∈ Finset.antidiagonal n, G.dg p.1 a * G.dg p.2 b := by
  simp [dg, map_mul, Polynomial.coeff_mul]

/-- The grade-`0` component is the augmentation. -/
theorem dg_zero_eq_eps (a : R) : G.dg 0 a = G.incl (G.eps a) := G.psi_coeff_zero a

@[simp] theorem dg_one (n : ℕ) : G.dg n (1 : R) = if n = 0 then 1 else 0 := by
  simp [dg, Polynomial.coeff_one]

/-- An element with no nonzero graded component is `0`. -/
theorem eq_zero_of_dg_eq_zero {a : R} (h : ∀ n, G.dg n a = 0) : a = 0 := by
  have hz : G.psi a = 0 := AddMonoidAlgebra.ext <| Finsupp.ext fun n => by simpa [dg] using h n
  rw [← G.evalOne_psi a, hz, map_zero]

/-- A nonzero element has a nonzero graded component. -/
theorem exists_dg_ne_zero {a : R} (h : a ≠ 0) : ∃ n, G.dg n a ≠ 0 := by
  by_contra hc
  push Not at hc
  exact h (G.eq_zero_of_dg_eq_zero hc)

/-! ### Homogeneous elements -/

/-- `x` is homogeneous of degree `d`: the coaction sends it to `x·u^d`. -/
def IsHomog (d : ℕ) (x : R) : Prop := G.psi x = Polynomial.monomial d x

theorem isHomog_one : G.IsHomog 0 (1 : R) := by simp [IsHomog]

section Homog

variable {G}

theorem IsHomog.mul {d e : ℕ} {x y : R} (hx : G.IsHomog d x) (hy : G.IsHomog e y) :
    G.IsHomog (d + e) (x * y) := by
  rw [IsHomog, map_mul, hx, hy, Polynomial.monomial_mul_monomial]

theorem IsHomog.pow {d : ℕ} {x : R} (hx : G.IsHomog d x) (m : ℕ) :
    G.IsHomog (d * m) (x ^ m) := by
  rw [IsHomog, map_pow, hx, Polynomial.monomial_pow]

theorem IsHomog.dg_eq_zero {d : ℕ} {x : R} (hx : G.IsHomog d x) {n : ℕ} (hn : n ≠ d) :
    G.dg n x = 0 := by
  rw [dg, hx, Polynomial.coeff_monomial, Finsupp.single_apply]
  exact ite_eq_right_iff.mpr fun h => absurd h.symm hn

theorem IsHomog.dg_self {d : ℕ} {x : R} (hx : G.IsHomog d x) : G.dg d x = x := by
  rw [dg, hx, Polynomial.coeff_monomial, Finsupp.single_apply]
  simp

/-- A left multiple of a homogeneous element of degree `d` has no component below degree `d`. -/
theorem IsHomog.dg_mul_eq_zero {d : ℕ} {x : R} (hx : G.IsHomog d x) {n : ℕ} (hn : n < d) (y : R) :
    G.dg n (x * y) = 0 := by
  rw [dg_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [hx.dg_eq_zero (by omega), zero_mul]

/-- A right multiple of a homogeneous element of degree `d` has no component below degree `d`. -/
theorem IsHomog.dg_mul_eq_zero' {d : ℕ} {x : R} (hx : G.IsHomog d x) {n : ℕ} (hn : n < d) (y : R) :
    G.dg n (y * x) = 0 := by
  rw [dg_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  have := Finset.mem_antidiagonal.mp hp
  rw [hx.dg_eq_zero (by omega), mul_zero]

end Homog

/-! ### Idempotents

A connected grading pins the idempotents down to the base ring: this is the grading half of
DART's `PROP_000037` ("strongly connected"). -/

/-- An idempotent with vanishing augmentation is `0`: all of its graded components vanish, by
strong induction on the degree. -/
theorem eq_zero_of_isIdempotentElem_of_eps_eq_zero {e : R} (he : IsIdempotentElem e)
    (h0 : G.eps e = 0) : e = 0 := by
  refine G.eq_zero_of_dg_eq_zero fun n => ?_
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [G.dg_zero_eq_eps, h0, map_zero]
    · conv_lhs => rw [← he.eq]
      rw [dg_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum := Finset.mem_antidiagonal.mp hp
      rcases Nat.lt_or_ge p.1 n with h | h
      · rw [ih p.1 h, zero_mul]
      · have hp2 : p.2 = 0 := by omega
        rw [hp2, G.dg_zero_eq_eps, h0, map_zero, mul_zero]

include G in
/-- **A connected grading forces the idempotents into the base ring.**  If `k` has no idempotents
other than `0` and `1` (e.g. `k` a field or a domain), neither does `R`.  This is DART's
`PROP_000037`. -/
theorem isIdempotentElem_eq_zero_or_one [IsLeftCancelMulZero k] {e : R}
    (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  have heps : IsIdempotentElem (G.eps e) := by
    have := congrArg G.eps he.eq
    rwa [map_mul] at this
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp heps with h | h
  · exact Or.inl (G.eq_zero_of_isIdempotentElem_of_eps_eq_zero he h)
  · refine Or.inr ?_
    have he' : IsIdempotentElem (1 - e) := IsIdempotentElem.one_sub he
    have h0 : G.eps (1 - e) = 0 := by rw [map_sub, map_one, h, sub_self]
    have := G.eq_zero_of_isIdempotentElem_of_eps_eq_zero he' h0
    exact (sub_eq_zero.mp this).symm

end Coaction

end DartLean
