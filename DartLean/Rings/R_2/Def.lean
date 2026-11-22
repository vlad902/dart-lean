module

public import DartLean.Attributes
public import Mathlib.Data.Finset.Attr
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_2 := Rat

instance : Field R_2 := Rat.instField

instance : Nontrivial R_2 := by unfold R_2; infer_instance

attribute [dart_ring] R_2

end DartLean
