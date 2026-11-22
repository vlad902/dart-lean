module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_149.Elements

@[expose] public section

namespace DartLean

universe u

/-- `k[[x, y]]/(x², xy)` is **local**: `k[[x, y]]` is local (a power series ring over a field) and
`(x², xy)` is proper, so the quotient is local. -/
@[dart_ring_property]
theorem P_23_R_149 (prm : R_149.Param.{u}) : P_23 (R_149 prm) := by
  dsimp [P_23]
  infer_instance

end DartLean
