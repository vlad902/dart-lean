module

public import DartLean.Slop.Rings.R_64.Def
public import DartLean.RingProperties.P_8.Def

@[expose] public section

/-! # `R_64`: ring-property facts -/

namespace DartLean

/-- **`PROP_000008` (domain) for `RING_000064`**. -/
@[dart_ring_property]
theorem P_8_R_64 : P_8 R_64 :=
  (inferInstance : IsDomain R_64)

end DartLean
