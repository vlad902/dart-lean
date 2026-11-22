module

public import DartLean.Slop.Rings.R_86.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Rings.R_86.P_generated

@[expose] public section

open MvPolynomial Matrix

namespace DartLean

@[dart_ring_fact]
theorem R_86_card_eq : Cardinal.mk R_86 = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 R_86

/-! # `DIM_000002` (composition length) for `RING_000086`: `∞` on both sides

`R_86` is a domain (`R_86_isDomain`, DART's `PROP_000008` on both sides: "subring of a division
ring") but not a division ring (`not_P_2_R_86`).  An Artinian domain *is* a division ring
(`isUnit_of_isArtinianRing_of_isDomain`), so `R_86` is Artinian on neither side — `P_2` is
symmetric, so the single refutation covers `R_86ᵐᵒᵖ` too. -/

/-- DART's `DIM_000002` (composition length) for `RING_000086`, **left** value: `∞`. -/
@[dart_ring_fact]
theorem R_86_length_eq : Module.length R_86 R_86 = ⊤ :=
  haveI := R_86_isDomain
  length_self_eq_top_of_isDomain_not_P_2 not_P_2_R_86

/-- DART's `DIM_000002` (composition length) for `RING_000086`, **right** value: `∞`. -/
@[dart_ring_fact]
theorem R_86_length_op_eq : Module.length R_86ᵐᵒᵖ R_86ᵐᵒᵖ = ⊤ :=
  haveI := R_86_isDomain
  length_op_eq_top_of_isDomain_not_P_2 not_P_2_R_86

end DartLean
