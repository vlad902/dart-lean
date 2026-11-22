module

public import DartLean.Attributes
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_1 := Int

instance : CommRing R_1 := by unfold R_1; infer_instance

instance : Nontrivial R_1 := by unfold R_1; infer_instance

attribute [dart_ring] R_1

end DartLean
