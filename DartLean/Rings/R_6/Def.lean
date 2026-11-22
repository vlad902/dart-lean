module

public import DartLean.Attributes
public import Mathlib.Algebra.Polynomial.Basic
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

open Cardinal Polynomial

namespace DartLean

@[implicit_reducible]
def R_6 := ℤ[X]

noncomputable instance : CommRing R_6 := inferInstanceAs (CommRing ℤ[X])

instance : Nontrivial R_6 := by unfold R_6; infer_instance

attribute [dart_ring] R_6

end DartLean
