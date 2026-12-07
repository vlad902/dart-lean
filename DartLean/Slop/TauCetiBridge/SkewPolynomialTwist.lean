module

public import Mathlib.Algebra.SkewPolynomial.Basic
public import TauCeti.Algebra.OreExtension.SkewPolynomial

@[expose] public section

namespace DartLean

/-- Under the `Multiplicative ℕ`-action by the iterates of an endomorphism `φ`, Mathlib's twist
`SkewPolynomial.φ` (read off the action of the generator) is exactly `φ`. -/
theorem phi_powersMulSemiringAction {R : Type*} [Semiring R] (φ : R →+* R) :
    letI := φ.powersMulSemiringAction; (SkewPolynomial.φ : R →+* R) = φ := by
  let := φ.powersMulSemiringAction
  ext r
  rw [SkewPolynomial.φ_def, MulSemiringAction.toRingHom_apply,
    RingHom.powersMulSemiringAction_smul, Function.iterate_one]

end DartLean
