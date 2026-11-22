module

public import Mathlib.Algebra.Field.ZMod
public import DartLean.Attributes
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

open Cardinal

namespace DartLean

-- `RING_000102` is exactly `ℤ/(2)`, no representative choice needed.
@[implicit_reducible]
def R_102 := ZMod 2

instance : Field R_102 := by unfold R_102; infer_instance

attribute [dart_ring] R_102

end DartLean
