module

public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import DartLean.Attributes

@[expose] public section

open MvPolynomial

namespace DartLean

/-! # DART `RING_000207`: the polynomial ring `ℚ[x, y]`

Nothing here is bespoke — `MvPolynomial (Fin 2) ℚ` already carries every instance DART's entry
needs (domain, Noetherian, UFD, Jacobson, regular).  The only facts that take an argument are
the ones DART records as *subsets*: the Jacobson radical, the nilpotents, the idempotents, the
zero divisors, the singular ideals and the socles are all `{0}` (resp. `{0, 1}`), and the
cardinality is `ℵ₀`. -/

/-- DART `RING_000207`, the polynomial ring `ℚ[x, y]` in two variables over `ℚ`. -/
@[implicit_reducible]
noncomputable def R_207 := MvPolynomial (Fin 2) ℚ

noncomputable instance : CommRing R_207 := inferInstanceAs (CommRing (MvPolynomial (Fin 2) ℚ))

instance R_207_isDomain : IsDomain R_207 := inferInstanceAs (IsDomain (MvPolynomial (Fin 2) ℚ))

instance : Nontrivial R_207 := R_207_isDomain.toNontrivial

instance R_207_isNoetherianRing : IsNoetherianRing R_207 :=
  inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin 2) ℚ))

instance R_207_uniqueFactorizationMonoid : UniqueFactorizationMonoid R_207 :=
  inferInstanceAs (UniqueFactorizationMonoid (MvPolynomial (Fin 2) ℚ))

instance R_207_isJacobsonRing : IsJacobsonRing R_207 :=
  inferInstanceAs (IsJacobsonRing (MvPolynomial (Fin 2) ℚ))

instance R_207_isRegularRing : IsRegularRing R_207 :=
  inferInstanceAs (IsRegularRing (MvPolynomial (Fin 2) ℚ))

noncomputable instance : Algebra ℚ R_207 :=
  inferInstanceAs (Algebra ℚ (MvPolynomial (Fin 2) ℚ))

instance R_207_finiteType : Algebra.FiniteType ℚ R_207 :=
  inferInstanceAs (Algebra.FiniteType ℚ (MvPolynomial (Fin 2) ℚ))

/-- The generator `x ∈ ℚ[x, y]`, used as the witness that `R_207` is not a field. -/
noncomputable def x_207 : R_207 := (X 0 : MvPolynomial (Fin 2) ℚ)

/-- `ℚ[x, y]` is not a field: `x` is nonzero but not invertible (evaluation at the origin sends
any inverse relation `x * b = 1` to `0 = 1`). -/
theorem R_207_not_isField : ¬ IsField R_207 := by
  rintro ⟨-, -, h⟩
  have hx : x_207 ≠ 0 := MvPolynomial.X_ne_zero 0
  obtain ⟨b, hb⟩ := h hx
  have := congrArg (MvPolynomial.eval (0 : Fin 2 → ℚ)) hb
  simp [x_207] at this

/-! ### Cardinality: `ℵ₀` -/

theorem R_207_countable : Countable R_207 := by
  have e : MvPolynomial (Fin 2) ℚ ≃ ((Fin 2 →₀ ℕ) →₀ ℚ) := AddMonoidAlgebra.coeffEquiv
  exact Countable.of_equiv _ e.symm

theorem R_207_infinite : Infinite R_207 := by
  have h : Infinite (MvPolynomial (Fin 2) ℚ) :=
    Infinite.of_injective (MvPolynomial.C : ℚ → MvPolynomial (Fin 2) ℚ)
      (MvPolynomial.C_injective (Fin 2) ℚ)
  exact h

/-! ### Subsets DART records -/

attribute [dart_ring] R_207

end DartLean
