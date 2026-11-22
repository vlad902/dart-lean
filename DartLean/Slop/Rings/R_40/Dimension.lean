module

public import DartLean.Slop.Rings.R_40.Subsets
public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Dimension.GlobalDimNonReduced

@[expose] public section

namespace DartLean

/-- **DART's recorded cardinality `ℵ₀` for `RING_000040`.**  `R_40 prm` is, on the nose,
`SkewSquareZero.Dual (R_40A prm)`, and `k := R_40A prm` is countable and infinite by `Param`. -/
@[dart_ring_fact]
theorem R_40_card_eq (prm : R_40.Param.{u}) : Cardinal.mk (R_40 prm) = Cardinal.aleph0 :=
  SkewSquareZero.card_dual_eq_aleph0

/-- **`RING_000040` has Loewy length `2` on the left** (`DIM_000007`): `R_40` is on the nose
`Dual k`, local with `J² = 0 ≠ J`. -/
@[dart_ring_fact]
theorem R_40_loewyLength_eq (prm : R_40.Param.{u}) : loewyLengthLeft (R_40 prm) = 2 :=
  SkewSquareZero.dual_loewyLengthLeft_eq (k := R_40A prm)

/-- **`RING_000040` has Loewy length `2` on the right** (`DIM_000007`). -/
@[dart_ring_fact]
theorem R_40_loewyLength_op_eq (prm : R_40.Param.{u}) : loewyLengthLeft (R_40 prm)ᵐᵒᵖ = 2 :=
  SkewSquareZero.dual_loewyLengthRight_eq (k := R_40A prm)

/-- `R_40` has a nonzero nonunit: the nilpotent `(0, 1)`. -/
theorem R_40_exists_ne_zero_not_isUnit (prm : R_40.Param.{u}) :
    ∃ x : R_40 prm, x ≠ 0 ∧ ¬ IsUnit x := by
  have hne : (SkewSquareZero.pair 0 1 : R_40 prm) ≠ 0 := by
    intro h
    exact one_ne_zero (α := prm.k) (congrArg TrivSqZeroExt.snd h)
  have hnil : IsNilpotent (SkewSquareZero.pair 0 1 : R_40 prm) := by
    have : (SkewSquareZero.pair 0 1 : R_40 prm) ∈ nilpotents (R_40 prm) := by
      rw [R_40_nilpotents_eq]; simp
    exact this
  exact exists_ne_zero_not_isUnit_of_isNilpotent hnil hne

/-- **`DIM_000004` right for `RING_000040`: global dimension `∞`.** `R_40ᵐᵒᵖ` is a left Artinian
local ring with `J ≠ 0` (Walker; Chatters–Hajarnavis 10.6). -/
@[dart_ring_fact]
theorem R_40_globalDimension_op_eq (prm : R_40.Param.{u}) :
    globalDimension.{u} (R_40 prm)ᵐᵒᵖ = ⊤ := by
  have : IsArtinianRing (R_40 prm)ᵐᵒᵖ := P_63_right_R_40 prm
  have : IsLocalRing (R_40 prm) := P_23_R_40 prm
  exact globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing _
    (R_40_exists_ne_zero_not_isUnit prm)

/-- **`DIM_000002` right for `RING_000040`: composition length `2`.**  `R_40ᵐᵒᵖ` is
`(Dual k)ᵐᵒᵖ = k[x; s]/(x²)`, whose left composition series is `0 ⊂ (x) ⊂ R`. -/
@[dart_ring_fact]
theorem R_40_length_op_eq (prm : R_40.Param.{u}) :
    Module.length (R_40 prm)ᵐᵒᵖ (R_40 prm)ᵐᵒᵖ = 2 :=
  SkewSquareZero.length_op_dual_eq_two (k := R_40A prm)

/-- **`DIM_000004` left for `RING_000040`: global dimension `∞`.**  `R_40` is not left
Noetherian, so Walker's theorem does not apply; instead the radical `0 ⊕ k` is a loop: the simple
module `k = R ⧸ J` is a direct summand of `J` (`SkewSquareZero.globalDimension_dual_eq_top`). -/
@[dart_ring_fact]
theorem R_40_globalDimension_eq (prm : R_40.Param.{u}) :
    globalDimension.{u} (R_40 prm) = ⊤ :=
  SkewSquareZero.globalDimension_dual_eq_top (k := R_40A prm)

/-- **`DIM_000005` for `RING_000040`: weak global dimension `∞`.**  The same loop as for the
left global dimension, run through the flat version
(`GlobalDimNonReduced.weakGlobalDim_skewDual_eq_top`). -/
@[dart_ring_fact]
theorem R_40_weakGlobalDim_eq (prm : R_40.Param.{u}) : weakGlobalDim (R_40 prm) = ⊤ :=
  GlobalDimNonReduced.weakGlobalDim_skewDual_eq_top (k := R_40A prm)

end DartLean
