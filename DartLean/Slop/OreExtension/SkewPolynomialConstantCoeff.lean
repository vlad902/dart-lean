module

public import DartLean.Slop.OreExtension.SkewPolynomialDomain

@[expose] public section

namespace DartLean

namespace SkewPolynomial

open Multiplicative

variable {R : Type*} [Ring R] [MulSemiringAction (Multiplicative ℕ) R]

/-! # The constant-coefficient ring homomorphism of a skew polynomial ring

In `R[Y; φ]` the product rule is `coeff (f * g) n = ∑_{i+j=n} coeff f i · φ^i (coeff g j)`
(`DartLean.SkewPolynomial.coeff_mul`), so at `n = 0` the sum has the single term
`coeff f 0 · φ^0 (coeff g 0) = coeff f 0 · coeff g 0`: **`f ↦ coeff f 0` is a ring
homomorphism `R[Y; φ] →+* R`**, exactly as in the untwisted case.  The twisting is invisible in
degree `0` for any `φ`, so no hypothesis on `φ` is needed.

Mathlib's `Mathlib/Algebra/SkewPolynomial/Basic.lean` has `coeff` but no `constantCoeff`, so this
is supplied here.  (It is the "set `Y = 0`" evaluation map; the analogue for `Polynomial` is
`Polynomial.constantCoeff`.)
-/

/-- **The constant coefficient of a skew polynomial, as a ring homomorphism** `R[Y; φ] →+* R`. -/
def constantCoeffHom : SkewPolynomial R →+* R where
  toFun f := f.coeff 0
  map_one' := SkewPolynomial.coeff_one_zero
  map_zero' := SkewPolynomial.coeff_zero 0
  map_add' f g := SkewPolynomial.coeff_add f g 0
  map_mul' f g := by
    have h := DartLean.SkewPolynomial.coeff_add_ord_mul (f := f) (g := g) (a := 0) (b := 0)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (fun j hj => absurd hj (Nat.not_lt_zero j))
    simpa using h

@[simp] theorem constantCoeffHom_apply (f : SkewPolynomial R) :
    constantCoeffHom f = f.coeff 0 := rfl

end SkewPolynomial

end DartLean
