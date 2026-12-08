module

public import Mathlib.Data.Finset.Attr
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

/-! # Quasi-regularity of the Jacobson radical

`1 - j` is a unit for every `j` in the (noncommutative) Jacobson radical `Ring.jacobson R`.
Mathlib only has this for the commutative `Ideal.jacobson`; here it is read off TauCeti's
`mem_jacobson_iff_isUnit_one_add_mul_left`. -/

namespace DartLean

end DartLean
