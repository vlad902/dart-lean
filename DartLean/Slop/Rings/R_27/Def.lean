module

public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_27 := PowerSeries ℝ

noncomputable instance : CommRing R_27 := inferInstanceAs (CommRing (PowerSeries ℝ))

instance : Nontrivial R_27 := inferInstanceAs (Nontrivial (PowerSeries ℝ))

attribute [dart_ring] R_27

end DartLean
