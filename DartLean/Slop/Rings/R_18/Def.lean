module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import DartLean.Attributes

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_18 := AlgebraicClosure ℚ

noncomputable instance : Field R_18 := AlgebraicClosure.instField ℚ

attribute [dart_ring] R_18

end DartLean
