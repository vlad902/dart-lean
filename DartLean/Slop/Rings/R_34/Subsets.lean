module

public import DartLean.Slop.Rings.R_34.Def
public import DartLean.Slop.Rings.R_34.P_113

@[expose] public section

open Cardinal Polynomial

namespace DartLean

/-- The units of `ℤ[(1+√-19)/2]` are `±1`. -/
@[dart_ring_fact]
theorem R_34_units_eq : units R_34 = {1, -1} := by
  ext x
  exact R_34_isUnit_iff

end DartLean
