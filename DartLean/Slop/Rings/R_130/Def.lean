module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.UnitInterval
public import DartLean.Attributes

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_130 := C(unitInterval, ℝ)

noncomputable instance : CommRing R_130 := inferInstanceAs (CommRing C(unitInterval, ℝ))

instance : Nontrivial R_130 := inferInstanceAs (Nontrivial (C(unitInterval, ℝ)))

-- DART lists no cardinality/Krull dimension for `R_130`.

attribute [dart_ring] R_130

end DartLean
