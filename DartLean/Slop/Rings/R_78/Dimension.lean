module

public import DartLean.Slop.Rings.R_78.Def
public import DartLean.Slop.Rings.R_78.Properties
public import DartLean.Slop.Rings.R_39.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_57.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

variable {prm : R_78.Param}

/-- **`RING_000078` has cardinality `𝔠`** (`DIM_000003`): `R_78ᵐᵒᵖ ≅ R_39`
(`R_39.equivR78Op`) and `#R_39 = 𝔠`. -/
@[dart_ring_fact]
theorem R_78_card_eq (prm : R_78.Param) : Cardinal.mk (R_78 prm) = Cardinal.continuum := by
  rw [← (R_39_card_eq prm), R_39.equivR78Op.toEquiv.cardinal_eq,
    MulOpposite.opEquiv.cardinal_eq]

end DartLean
