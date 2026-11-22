module

public import DartLean.RingProperties.P_3.Def
public import Mathlib.RingTheory.SimpleRing.Matrix
public import DartLean.Slop.Rings.R_12.Def

@[expose] public section

namespace DartLean

/-- **`PROP_000003` (simple) holds for `RING_000012`**: `Mₙ(ℚ)` is a simple ring, `ℚ` being a
field (`DivisionRing.isSimpleRing`) and matrix rings over a simple ring being simple
(`IsSimpleRing.matrix`). `P_3` is a `SymmetricRingProperty`, so this covers both recorded sides.
-/
@[dart_ring_property]
theorem P_3_R_12 (prm : R_12.Param) : P_3 (R_12 prm) :=
  (inferInstance : IsSimpleRing (Matrix (Fin prm.n) (Fin prm.n) ℚ))

end DartLean
