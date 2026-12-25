module

public import DartLean.Slop.Rings.R_228.DorrohProperties
public import DartLean.Slop.Rings.R_228.Def

@[expose] public section

/-! # Dimensions of `RING_000228` -/

namespace DartLean

/-- `R_228` has Krull dimension one: every prime contains the kernel of a surjection onto `ℤ` or
onto `R_221`. -/
@[dart_ring_fact]
theorem R_228_krullDim_eq : ringClassicalKrullDim R_228 = 1 :=
  R_221.DorrohExt.krullDim_eq_one (D := ℤ)

@[dart_ring_fact]
theorem R_228_card_eq : Cardinal.mk R_228 = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 (R_221.DorrohExt ℤ)

end DartLean
