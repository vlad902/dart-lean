module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

namespace DartLean

open MvPolynomial

/-! # `K[x, y] ≃ (K[y])[x]`

Mathlib's `MvPolynomial.finSuccEquiv` peels one variable off a `Fin (n+1)`-indexed polynomial
ring; iterating it twice and collapsing the empty-variable ring identifies
`MvPolynomial (Fin 2) K` with `Polynomial (Polynomial K)`. Working on the right-hand side makes
one-variable tools (degrees in `x`, Gauss's lemma, Eisenstein's criterion at a prime of `K[y]`)
available for two-variable polynomials. -/

variable (K : Type*) [CommRing K]

/-- `K[y] ≃ K[Fin 1]`, i.e. `MvPolynomial (Fin 1) K ≃+* Polynomial K`. -/
noncomputable def mvPolyFinOneEquiv : MvPolynomial (Fin 1) K ≃+* Polynomial K :=
  (MvPolynomial.finSuccEquiv K 0).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.isEmptyAlgEquiv K (Fin 0)).toRingEquiv)

@[simp]
theorem mvPolyFinOneEquiv_X : mvPolyFinOneEquiv K (X 0) = Polynomial.X := by
  simp [mvPolyFinOneEquiv, MvPolynomial.finSuccEquiv_X_zero]

/-- `K[x, y] ≃ (K[y])[x]`, sending `x ↦ X` and `y ↦ C X`. -/
noncomputable def mvPolyFinTwoEquiv : MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (mvPolyFinOneEquiv K))

@[simp]
theorem mvPolyFinTwoEquiv_X_zero : mvPolyFinTwoEquiv K (X 0) = Polynomial.X := by
  simp [mvPolyFinTwoEquiv, mvPolyFinOneEquiv, MvPolynomial.finSuccEquiv_X_zero]

@[simp]
theorem mvPolyFinTwoEquiv_X_one :
    mvPolyFinTwoEquiv K (X 1) = Polynomial.C Polynomial.X := by
  have h1 : (MvPolynomial.finSuccEquiv K 1) (X 1) = Polynomial.C (X 0) :=
    MvPolynomial.finSuccEquiv_X_succ (j := 0)
  change Polynomial.mapEquiv (mvPolyFinOneEquiv K)
    ((MvPolynomial.finSuccEquiv K 1) (X 1)) = _
  rw [h1]
  change Polynomial.map (mvPolyFinOneEquiv K : MvPolynomial (Fin 1) K →+* Polynomial K)
    (Polynomial.C (X 0)) = _
  rw [Polynomial.map_C]
  simp

/-- Setting `x := 0` in `K[x, y]`, as a ring hom `K[x, y] → K[y]`. -/
noncomputable def evalXZero : MvPolynomial (Fin 2) K →+* Polynomial K :=
  (Polynomial.evalRingHom 0).comp (mvPolyFinTwoEquiv K).toRingHom

@[simp]
theorem evalXZero_X_zero : evalXZero K (X 0) = 0 := by
  simp [evalXZero]

@[simp]
theorem evalXZero_X_one : evalXZero K (X 1) = Polynomial.X := by
  simp [evalXZero]

variable {K}

/-- A two-variable polynomial vanishing at `x = 0` is divisible by `x`. -/
theorem X_zero_dvd_of_evalXZero_eq_zero {f : MvPolynomial (Fin 2) K}
    (h : evalXZero K f = 0) : X 0 ∣ f := by
  have h0 : Polynomial.eval 0 (mvPolyFinTwoEquiv K f) = 0 := h
  have hdvd : Polynomial.X ∣ mvPolyFinTwoEquiv K f := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
    exact h0
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨(mvPolyFinTwoEquiv K).symm q, ?_⟩
  apply (mvPolyFinTwoEquiv K).injective
  rw [map_mul, mvPolyFinTwoEquiv_X_zero, RingEquiv.apply_symm_apply]
  exact hq

end DartLean
