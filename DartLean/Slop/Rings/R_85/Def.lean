module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.ContinuousFunctionalCalculus

@[expose] public section

open Cardinal

namespace DartLean

/-- The field of 2-adic numbers `ℚ_[2]`. -/
@[implicit_reducible]
noncomputable def R_85 := Padic 2

noncomputable instance : Field R_85 := by unfold R_85; infer_instance

attribute [dart_ring] R_85

end DartLean
