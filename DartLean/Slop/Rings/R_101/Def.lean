module

public import Mathlib.FieldTheory.RatFunc.Basic
public import DartLean.Attributes

@[expose] public section

open Cardinal

namespace DartLean

/-- RING_000101: `ℚ(x)`, the field of rational functions over `ℚ`. -/
@[implicit_reducible]
def R_101 := RatFunc ℚ

noncomputable instance : Field R_101 := by unfold R_101; infer_instance

attribute [dart_ring] R_101

end DartLean
