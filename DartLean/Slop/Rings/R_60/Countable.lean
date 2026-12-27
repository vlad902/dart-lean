module

public import DartLean.Slop.Rings.R_60.Def
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.Data.Rat.Encodable
public import Mathlib.Data.NNRat.Encodable

@[expose] public section

namespace DartLean

/-- `R_60` is countable: it is a localization of a subalgebra of `ℚ[ℚ≥0]`, whose elements are
finitely supported functions `ℚ≥0 → ℚ`. -/
instance R_60.countable (prm : R_60.Param) : Countable (R_60 prm) := by
  have : Countable ℚ≥0 := inferInstance
  have : Countable (R_60.Amb prm) :=
    Function.Injective.countable (f := fun x : R_60.Amb prm => x.coeff)
      fun a b h => AddMonoidAlgebra.ext h
  exact (IsLocalization.mk'_surjective (R_60.T prm) (S := R_60 prm)).countable

end DartLean
