module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_3 := Real

noncomputable instance : Field R_3 := Real.instField

attribute [dart_ring] R_3

end DartLean
