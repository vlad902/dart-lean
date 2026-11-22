module

public import DartLean.Slop.Rings.R_184.Def
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.KrullDimension.PID
public import Mathlib.RingTheory.PowerSeries.Inverse

@[expose] public section

namespace DartLean

/-- **`#R_184 = 𝔠`** (DART `DIM_000003`): `ℚ[[X]]` is `ℕ → ℚ` as a set. -/
@[dart_ring_fact]
theorem R_184_card_eq : Cardinal.mk R_184 = Cardinal.continuum :=
  mk_arrow_eq_continuum (by simpa using Cardinal.aleph0_le_continuum)

end DartLean
