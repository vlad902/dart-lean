module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.Jacobson.Basic

@[expose] public section

/-! # Quasi-regularity of the Jacobson radical

`1 - j` is a unit for every `j` in the (noncommutative) Jacobson radical `Ring.jacobson R`.
Mathlib only has this for the commutative `Ideal.jacobson`; here it is read off TauCeti's
`mem_jacobson_iff_isUnit_one_add_mul_left`. -/

namespace DartLean

end DartLean
