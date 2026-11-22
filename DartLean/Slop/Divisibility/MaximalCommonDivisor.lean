module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas

@[expose] public section

/-!
# Maximal common divisors, and Roitman's Proposition 1.1

M. Roitman, *Polynomial extensions of atomic domains*, J. Pure Appl. Algebra **87** (1993),
187–199, "Preliminaries" (p. 188) and Proposition 1.1 (p. 188).

Roitman's terminology, verbatim (p. 188):

> Let `S` be a subset of `R`.  We denote the set of all nonzero common divisors of the elements
> in `S` by `CD_R(S)`.  An element `m` in `CD_R(S)` is called a maximal common divisor (for short
> an MCD) of `S`, if `m` is associated with any element in `CD_R(S)` which is divisible by `m`.
> […]  Recall that `R` is a *weak GCD domain* if every two nonzero elements in `R` have an MCD.

Note this is *weaker* than having a gcd: a gcd is an MCD, but an MCD need not be a gcd.

The main result here is the half of Roitman's Proposition 1.1 (p. 188) used to refute atomicity
of a polynomial ring:

> (2) ⇒ (1)  Let `f = aₙXⁿ + ⋯ + a₀` be an indecomposable polynomial in `R[X]` of positive
> degree.  Let `f = f₁f₂⋯f_k` be an irreducible decomposition of `f`.  Since `f` is
> indecomposable, we may assume that `f₁, …, f_{k-1}` are in `R`.  Let `m = f₁ ⋯ f_{k-1}`, so `m`
> is a common divisor in `R` of the coefficients of `f`. […]  we obtain that `d` is invertible,
> so `m` is an MCD of the coefficients of `f`.

Specialised to `f = a + bX`, which is automatically indecomposable because its degree is `1`:
if `R[X]` is atomic then every two nonzero elements of `R` have an MCD, i.e. `R` is weak GCD.
(Roitman states this consequence right after the proposition: "In particular, if `R[X]` is
atomic, then `R` is weak GCD [1, Theorem 1.3(a)]".)
-/

namespace DartLean
namespace Roitman

/-- **Roitman's maximal common divisor** (p. 188): `m` is a nonzero common divisor of `a` and
`b`, and every nonzero common divisor that `m` divides is associated to `m`. -/
def IsMCD {A : Type*} [CommMonoidWithZero A] (a b m : A) : Prop :=
  m ≠ 0 ∧ m ∣ a ∧ m ∣ b ∧ ∀ t : A, t ≠ 0 → t ∣ a → t ∣ b → m ∣ t → Associated m t

/-- **Roitman's weak GCD domain** (p. 188): every two nonzero elements have an MCD. -/
def IsWeakGCD (A : Type*) [CommMonoidWithZero A] : Prop :=
  ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ m, IsMCD a b m

section PolyMCD

open Polynomial

variable {A : Type*} [CommRing A] [IsDomain A]

/-- A degree-`1` polynomial that factors into irreducibles factors as a constant times a single
irreducible of degree `1`.  (This is Roitman's "since `f` is indecomposable, we may assume that
`f₁, …, f_{k-1}` are in `R`", for the special case of degree `1`, where indecomposability is
automatic.) -/
theorem exists_const_mul_irreducible (l : List A[X]) (hl : ∀ g ∈ l, Irreducible g)
    (hdeg : l.prod.natDegree = 1) :
    ∃ (m : A) (g : A[X]), l.prod = C m * g ∧ Irreducible g ∧ g.natDegree = 1 := by
  induction l with
  | nil => simp at hdeg
  | cons h t ih =>
    have hh : Irreducible h := hl h (by simp)
    have ht : ∀ g ∈ t, Irreducible g := fun g hg ↦ hl g (by simp [hg])
    have hprod : (h :: t).prod = h * t.prod := by simp
    have htne : t.prod ≠ 0 := by
      intro h0
      rw [hprod, h0, mul_zero] at hdeg
      simp at hdeg
    have hhne : h ≠ 0 := hh.ne_zero
    have hsum : h.natDegree + t.prod.natDegree = 1 := by
      rw [← natDegree_mul hhne htne, ← hprod]
      exact hdeg
    rcases Nat.eq_zero_or_pos h.natDegree with h0 | h1
    · -- `h` is a constant; recurse on the tail
      have htdeg : t.prod.natDegree = 1 := by omega
      obtain ⟨m, g, hg, hgirr, hgdeg⟩ := ih ht htdeg
      refine ⟨h.coeff 0 * m, g, ?_, hgirr, hgdeg⟩
      rw [hprod, hg, map_mul, ← mul_assoc, ← eq_C_of_natDegree_eq_zero h0]
    · -- `h` has degree `1`, so the tail is a constant
      have hhdeg : h.natDegree = 1 := by omega
      have htdeg : t.prod.natDegree = 0 := by omega
      refine ⟨t.prod.coeff 0, h, ?_, hh, hhdeg⟩
      rw [hprod, mul_comm, ← eq_C_of_natDegree_eq_zero htdeg]

/-- **Roitman, Proposition 1.1 (2) ⇒ (1)** (p. 188), in the form used to refute atomicity of a
polynomial ring: if every nonzero nonunit of `A[X]` is a finite product of irreducibles, then any
two nonzero elements of `A` have a maximal common divisor. -/
theorem isWeakGCD_of_polynomial_atomic
    (hatomic : ∀ f : A[X], f ≠ 0 → ¬ IsUnit f →
      ∃ l : List A[X], (∀ g ∈ l, Irreducible g) ∧ l.prod = f) :
    IsWeakGCD A := by
  intro a b ha hb
  set f : A[X] := C a + C b * X with hf
  have hdeg : f.natDegree = 1 := by
    rw [hf, add_comm]
    rw [natDegree_add_C, natDegree_C_mul hb, natDegree_X]
  have hfne : f ≠ 0 := fun h0 ↦ by simp [h0] at hdeg
  have hfnu : ¬ IsUnit f := by
    intro h
    rw [Polynomial.isUnit_iff] at h
    obtain ⟨r, -, hr⟩ := h
    rw [← hr] at hdeg
    simp at hdeg
  obtain ⟨l, hl, hlp⟩ := hatomic f hfne hfnu
  obtain ⟨m, g, hfg, hgirr, hgdeg⟩ := exists_const_mul_irreducible l hl (by rw [hlp]; exact hdeg)
  rw [hlp] at hfg
  -- read off the two coefficients
  have hcoeff0 : a = m * g.coeff 0 := by
    have := congrArg (fun p : A[X] ↦ p.coeff 0) hfg
    simpa [hf, coeff_C_mul] using this
  have hcoeff1 : b = m * g.coeff 1 := by
    have := congrArg (fun p : A[X] ↦ p.coeff 1) hfg
    simpa [hf, coeff_C_mul] using this
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcoeff0
    exact ha hcoeff0
  refine ⟨m, hm0, ⟨_, hcoeff0⟩, ⟨_, hcoeff1⟩, fun t ht0 hta htb hmt ↦ ?_⟩
  obtain ⟨d, rfl⟩ := hmt
  -- `C (m*d) ∣ f = C m * g`, hence `C d ∣ g`
  obtain ⟨a', ha'⟩ := hta
  obtain ⟨b', hb'⟩ := htb
  have hCdvd : C (m * d) ∣ f := ⟨C a' + C b' * X, by
    rw [hf, ha', hb']; simp only [map_mul]; ring⟩
  have hCm : (C m : A[X]) ≠ 0 := fun h0 ↦ hm0 (by simpa using congrArg (fun p : A[X] ↦ p.coeff 0) h0)
  have hdg : (C d : A[X]) ∣ g := by
    obtain ⟨w, hw⟩ := hCdvd
    refine ⟨w, ?_⟩
    refine mul_left_cancel₀ hCm ?_
    rw [← hfg, hw, map_mul]
    ring
  obtain ⟨w, hw⟩ := hdg
  rcases hgirr.isUnit_or_isUnit hw with hu | hu
  · obtain ⟨ud, hud⟩ := Polynomial.isUnit_C.mp hu
    exact ⟨ud, by rw [hud]⟩
  · exfalso
    -- the cofactor of `C d` in `g` is a unit, so `g` is associated to `C d`, of degree `0`
    rw [hw] at hgdeg
    have hdne : (C d : A[X]) ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hw
      exact hgirr.ne_zero hw
    have hwne : w ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hw
      exact hgirr.ne_zero hw
    rw [natDegree_mul hdne hwne, natDegree_C] at hgdeg
    obtain ⟨uw, huw⟩ := hu
    have : w.natDegree = 0 := by
      rw [← huw]
      exact natDegree_coe_units uw
    omega

end PolyMCD

end Roitman
end DartLean
