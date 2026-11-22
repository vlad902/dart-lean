module

public import Mathlib.Algebra.Quaternion
public import DartLean.Attributes
public import Mathlib.Algebra.Order.Module.Field
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Cardinal

namespace DartLean

@[implicit_reducible]
def R_5 := Quaternion ℝ

noncomputable instance : DivisionRing R_5 := Quaternion.instDivisionRing

-- `ringKrullDim` (`Mathlib.RingTheory.KrullDimension.Basic`) requires `[CommSemiring R]`, but
-- `ℍ` is noncommutative (only a `DivisionRing`), so DART's "Krull dimension = 0" fact for this
-- ring can't even be *stated* with this repo's `ringKrullDim` — omitted rather than sorried.

attribute [dart_ring] R_5

end DartLean
