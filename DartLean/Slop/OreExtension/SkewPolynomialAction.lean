module

public import Mathlib.Algebra.SkewPolynomial.Basic

@[expose] public section

open Multiplicative

namespace DartLean

/-! # The `Multiplicative ℕ`-action attached to a ring endomorphism

Mathlib's `SkewPolynomial R` reads its twist `φ` off a `MulSemiringAction (Multiplicative ℕ) R`
instance (`φ a = (ofAdd 1) • a`), but supplies no way to build such an action from a given
endomorphism.  `iterateAction φ` is that construction: `(ofAdd n) • a = φⁿ(a)`.

`φ` is only required to be a ring **endomorphism**, so, unlike `SkewLaurent`'s twist, the action
cannot be routed through `zpowersHom (RingAut R)`. -/

/-- The action of `Multiplicative ℕ` on `R` by the iterates of a ring endomorphism `φ`.  Not an
instance: the twist of a skew polynomial ring is a choice, made once per ring. -/
@[instance_reducible]
def iterateAction {R : Type*} [Ring R] (φ : R →+* R) :
    MulSemiringAction (Multiplicative ℕ) R where
  smul m r := (⇑φ)^[m.toAdd] r
  one_smul _ := rfl
  mul_smul m n r := by
    change (⇑φ)^[(m * n).toAdd] r = (⇑φ)^[m.toAdd] ((⇑φ)^[n.toAdd] r)
    rw [← Function.iterate_add_apply]
    rfl
  smul_zero m := iterate_map_zero φ m.toAdd
  smul_add m r s := iterate_map_add φ m.toAdd r s
  smul_one m := iterate_map_one φ m.toAdd
  smul_mul m r s := iterate_map_mul φ m.toAdd r s

theorem iterateAction_smul {R : Type*} [Ring R] (φ : R →+* R) (m : Multiplicative ℕ) (r : R) :
    letI := iterateAction φ; m • r = (⇑φ)^[m.toAdd] r := rfl

/-- Under `iterateAction φ`, Mathlib's twist `SkewPolynomial.φ` (read off the action of
`ofAdd 1`) is exactly the endomorphism `φ` that generated the action. -/
theorem iterateAction_phi_eq {R : Type*} [Ring R] (φ : R →+* R) :
    letI := iterateAction φ; (SkewPolynomial.φ : R →+* R) = φ := by
  ext r
  change (⇑φ)^[(ofAdd 1 : Multiplicative ℕ).toAdd] r = φ r
  rfl

end DartLean
