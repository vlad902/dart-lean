module

public import DartLean.Slop.Rings.R_228.DorrohProperties
public import DartLean.Slop.Rings.R_229.Def

@[expose] public section

/-! # Dimensions of `RING_000229` -/

namespace DartLean

/-- `R_229` has Krull dimension one: every prime contains the kernel of a surjection onto `ℚ` or
onto `R_221`. -/
@[dart_ring_fact]
theorem R_229_krullDim_eq : ringClassicalKrullDim R_229 = 1 :=
  R_221.DorrohExt.krullDim_eq_one (D := ℚ)

@[dart_ring_fact]
theorem R_229_card_eq : Cardinal.mk R_229 = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 (R_221.DorrohExt ℚ)

end DartLean
