module

public import DartLean.Slop.Framework.CountabilityUniverse
public import DartLean.Slop.Rings.R_109.Def
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

namespace DartLean

universe u

/-- `𝔽̄₂` is countable: it is an algebraic extension of the finite field `𝔽₂`. -/
theorem countable_CozzensField : Countable CozzensField.{u} :=
  countable_of_isAlgebraic_univ (ULift.{u} (ZMod 2)) CozzensField.{u}

/-- A skew monoid algebra over countable data is countable: it is a structure wrapping a
`Finsupp`. -/
theorem countable_skewMonoidAlgebra {k G : Type*} [Zero k] [Countable k] [Countable G] :
    Countable (SkewMonoidAlgebra k G) :=
  Function.Injective.countable (f := SkewMonoidAlgebra.coeff)
    (fun a b h => by cases a; cases b; simpa using h)

/-- `R_109` is countable: `𝔽̄₂[t, t⁻¹; ρ]` has countable coefficients and countable exponents. -/
theorem R_109_countable : Countable R_109.{u} := by
  have h1 : Countable CozzensField.{u} := countable_CozzensField
  have h2 : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  exact countable_skewMonoidAlgebra

/-- `R_109` is infinite: the monomials `tⁿ` are pairwise distinct (`deg (tⁿ) = n`). -/
theorem R_109_infinite : Infinite R_109.{u} :=
  Infinite.of_injective (fun n : ℤ => (SkewLaurent.T n : SkewLaurent CozzensField.{u}))
    (fun a b h => by
      have := congrArg SkewLaurent.deg h
      simpa using this)

end DartLean
