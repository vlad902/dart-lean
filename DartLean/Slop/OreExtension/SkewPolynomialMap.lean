module

public import Mathlib.Algebra.SkewPolynomial.Basic

@[expose] public section

namespace DartLean

open Finset Multiplicative _root_.SkewPolynomial

/-! # Functoriality of `SkewPolynomial`, and elements with prescribed coefficients

Two utilities for `SkewPolynomial`:

* `SkewPolynomial.mk s v` — the skew polynomial with coefficients `v j` for `j ∈ s` and `0`
  elsewhere.  (One needs this to build a
  skew polynomial out of a coefficient recipe, e.g. to divide all coefficients by a fixed scalar.)
* `SkewPolynomial.mapRingHom f hf : R[Y; φ] →+* S[Y; φ]` for an **equivariant** ring homomorphism
  `f : R →+* S` (`f ∘ φ = φ ∘ f`), acting coefficientwise.  It is built from
  `SkewMonoidAlgebra.liftNCRingHom` applied to `C ∘ f` and `n ↦ Yⁿ`; the commutation hypothesis
  of `liftNCRingHom` is exactly equivariance.

`mapRingHom` is what lets one *reduce coefficients*: for Bergman's ring it turns the inclusion
`ℚ[X] ↪ ℚ(X)` into `ℚ[X][Y; α] ↪ ℚ(X)[Y; α]` and the residue map `ℚ[X] ↠ ℚ[X]/(Φₙ)` into
`ℚ[X][Y; α] ↠ (ℚ[X]/(Φₙ))[Y; ᾱ]`.
-/

namespace SkewPolynomial

section Mk

variable {R : Type*} [Ring R]

/-- The skew polynomial whose coefficient at `j ∈ s` is `v j`, and `0` off `s`. -/
noncomputable def mk (s : Finset ℕ) (v : ℕ → R) : SkewPolynomial R :=
  ∑ j ∈ s, monomial j (v j)

theorem coeff_mk [DecidableEq ℕ] (s : Finset ℕ) (v : ℕ → R) (m : ℕ) :
    coeff (mk s v) m = if m ∈ s then v m else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mk]
  | insert a s ha ih =>
      rw [mk, Finset.sum_insert ha, coeff_add, ← mk, ih, coeff_monomial]
      by_cases hma : m = a
      · subst hma
        simp [ha]
      · simp only [Finset.mem_insert, hma, false_or]
        rw [ite_eq_right (Ne.symm hma)]
        simp

end Mk

section Map

variable {R S : Type*} [Ring R] [Ring S]
variable [MulSemiringAction (Multiplicative ℕ) R] [MulSemiringAction (Multiplicative ℕ) S]

/-- Equivariance of `f` for the twisting endomorphisms, in iterated form. -/
theorem iterate_comm_of_comm {f : R →+* S} (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r))
    (n : ℕ) (r : R) : f ((⇑(φ : R →+* R))^[n] r) = (⇑(φ : S →+* S))^[n] (f r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hf]

/-- Powers of `Y` as a monoid homomorphism `Multiplicative ℕ →* S[Y; φ]`. -/
noncomputable def powX : Multiplicative ℕ →* SkewPolynomial S where
  toFun m := (X : SkewPolynomial S) ^ m.toAdd
  map_one' := pow_zero _
  map_mul' _a _b := pow_add _ _ _

/-- **Coefficientwise functoriality of `SkewPolynomial`.**  An equivariant ring homomorphism
`f : R →+* S` induces a ring homomorphism `R[Y; φ] →+* S[Y; φ]`. -/
noncomputable def mapRingHom (f : R →+* S)
    (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r)) :
    SkewPolynomial R →+* SkewPolynomial S :=
  SkewMonoidAlgebra.liftNCRingHom ((CRingHom : S →+* SkewPolynomial S).comp f) powX
    (by
      intro x y
      change (C (f (y • x)) : SkewPolynomial S) * (X : SkewPolynomial S) ^ y.toAdd
        = (X : SkewPolynomial S) ^ y.toAdd * C (f x)
      have hyx : (y • x : R) = (⇑(φ : R →+* R))^[y.toAdd] x := (φ_iterate_apply _ _).symm
      rw [C_mul_X_pow_eq_monomial, ← monomial_zero_left, X_pow_mul_monomial, Nat.zero_add, hyx,
        iterate_comm_of_comm hf])

@[simp] theorem mapRingHom_monomial (f : R →+* S)
    (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r)) (n : ℕ) (r : R) :
    mapRingHom f hf (monomial n r) = monomial n (f r) := by
  change SkewMonoidAlgebra.liftNC _ powX (SkewMonoidAlgebra.single (ofAdd n) r) = _
  rw [SkewMonoidAlgebra.liftNC_single]
  change (C (f r) : SkewPolynomial S) * (X : SkewPolynomial S) ^ n = _
  rw [C_mul_X_pow_eq_monomial]

@[simp] theorem coeff_mapRingHom (f : R →+* S)
    (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r)) (p : SkewPolynomial R) (m : ℕ) :
    coeff (mapRingHom f hf p) m = f (coeff p m) := by
  induction p using SkewPolynomial.induction with
  | h0 => simp
  | ha n r q _ _ ih =>
      rw [map_add, mapRingHom_monomial, coeff_add, coeff_add, ih, coeff_monomial, coeff_monomial,
        map_add]
      split_ifs <;> simp

theorem mapRingHom_injective (f : R →+* S)
    (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r)) (hinj : Function.Injective f) :
    Function.Injective (mapRingHom f hf) := by
  intro p q hpq
  refine SkewPolynomial.ext fun m => hinj ?_
  rw [← coeff_mapRingHom f hf, ← coeff_mapRingHom f hf, hpq]

/-- An element all of whose coefficients lie in the image of `f` is in the image of
`mapRingHom f`. -/
theorem exists_mapRingHom_eq (f : R →+* S)
    (hf : ∀ r : R, f ((φ : R →+* R) r) = (φ : S →+* S) (f r)) {a : SkewPolynomial S}
    (h : ∀ m, ∃ r : R, f r = coeff a m) : ∃ p : SkewPolynomial R, mapRingHom f hf p = a := by
  classical
  choose v hv using h
  refine ⟨mk (support a) v, SkewPolynomial.ext fun m => ?_⟩
  rw [coeff_mapRingHom, coeff_mk]
  split_ifs with hm
  · exact hv m
  · rw [map_zero]
    exact (notMem_support_iff.mp hm).symm

end Map

end SkewPolynomial

end DartLean
