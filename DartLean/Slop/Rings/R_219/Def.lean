module

public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes

@[expose] public section

namespace DartLean

/-- RING_000219: `𝔽₂(x)`, the field of rational functions over the field of two elements. -/
@[implicit_reducible]
def R_219 := RatFunc (ZMod 2)

noncomputable instance : Field R_219 := by unfold R_219; infer_instance

instance : Nontrivial R_219 := by unfold R_219; infer_instance

/-- `R_219` has characteristic `2`. -/
instance : CharP R_219 2 := by unfold R_219; infer_instance

attribute [dart_ring] R_219

end DartLean
