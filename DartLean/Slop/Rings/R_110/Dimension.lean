module

public import DartLean.Slop.Rings.R_110.Subsets

@[expose] public section

namespace DartLean

universe u

/-- **`#R_110 = ℵ₀`** (DART `DIM_000003`): for every parameter the ring is countably infinite (via `R_110EquivOpDual`, `#(Dual k) = ℵ₀`). -/
@[dart_ring_fact]
theorem R_110_card_eq (prm : R_110.Param.{u}) : Cardinal.mk (R_110 prm) = Cardinal.aleph0 := by
  have hns : ¬ Function.Surjective prm.σ := by
    have h := SkewSquareZero.not_surjective_of_not_finiteDimensional (k := prm.k)
      (by rw [iterateAction_phi_eq]; exact prm.infinite_index)
    rwa [iterateAction_phi_eq] at h
  have hinf : Infinite prm.k := infinite_of_endo_not_surjective hns
  rw [Cardinal.mk_congr (R_110EquivOpDual prm).toEquiv,
    show Cardinal.mk (SkewSquareZero.Dual prm.k)ᵐᵒᵖ = Cardinal.mk (SkewSquareZero.Dual prm.k) from
      Cardinal.mk_congr MulOpposite.opEquiv.symm,
    SkewSquareZero.card_dual_eq_aleph0]

/-- **`RING_000110` has Loewy length `2` on the left** (`DIM_000007`): `R_110 ≅ (Dual k)ᵐᵒᵖ`, local
with `J² = 0 ≠ J`. -/
@[dart_ring_fact]
theorem R_110_loewyLength_eq (prm : R_110.Param.{u}) : loewyLengthLeft (R_110 prm) = 2 :=
  SkewSquareZero.loewyLengthLeft_eq_two_of_equivOpDual (R_110EquivOpDual prm)

/-- **`RING_000110` has Loewy length `2` on the right** (`DIM_000007`). -/
@[dart_ring_fact]
theorem R_110_loewyLength_op_eq (prm : R_110.Param.{u}) : loewyLengthLeft (R_110 prm)ᵐᵒᵖ = 2 :=
  SkewSquareZero.loewyLengthRight_eq_two_of_equivOpDual (R_110EquivOpDual prm)

/-- `R_110` has a nonzero nonunit: the nilpotent element corresponding to `x`. -/
theorem R_110_exists_ne_zero_not_isUnit (prm : R_110.Param.{u}) :
    ∃ x : R_110 prm, x ≠ 0 ∧ ¬ IsUnit x := by
  set x : R_110 prm := (R_110EquivOpDual prm).symm (MulOpposite.op (SkewSquareZero.pair 0 1))
    with hx
  have hne : x ≠ 0 := by
    intro h
    have := congrArg (R_110EquivOpDual prm) h
    rw [hx, RingEquiv.apply_symm_apply, map_zero] at this
    have h3 : (SkewSquareZero.pair 0 1 : SkewSquareZero.Dual prm.k) = 0 :=
      MulOpposite.op_injective this
    exact one_ne_zero (α := prm.k) (congrArg TrivSqZeroExt.snd h3)
  have hnil : IsNilpotent x := (R_110_mem_nilpotents_iff prm x).mpr (by
    rw [hx, RingEquiv.apply_symm_apply]; rfl)
  exact exists_ne_zero_not_isUnit_of_isNilpotent hnil hne

/-- **`DIM_000004` left for `RING_000110`: global dimension `∞`.** A left Artinian local ring with
`J ≠ 0` has infinite global dimension (Walker; Chatters–Hajarnavis 10.6). -/
@[dart_ring_fact]
theorem R_110_globalDimension_eq (prm : R_110.Param.{u}) :
    globalDimension.{u} (R_110 prm) = ⊤ := by
  have : IsArtinianRing (R_110 prm) := P_63_left_R_110 prm
  have : IsLocalRing (R_110 prm) := P_23_R_110 prm
  exact globalDimension_eq_top_of_isArtinianRing_of_isLocalRing _
    (R_110_exists_ne_zero_not_isUnit prm)

/-- **`DIM_000005` for `RING_000110`: weak global dimension `∞`** (left Noetherian). -/
@[dart_ring_fact]
theorem R_110_weakGlobalDim_eq (prm : R_110.Param.{u}) : weakGlobalDim (R_110 prm) = ⊤ := by
  have : IsArtinianRing (R_110 prm) := P_63_left_R_110 prm
  rw [← globalDimension_eq_weakGlobalDim]
  exact R_110_globalDimension_eq prm

/-- **`DIM_000002` left for `RING_000110`: composition length `2`** (`0 ⊂ (x) ⊂ R`, for any
field and twist). -/
@[dart_ring_fact]
theorem R_110_length_eq (prm : R_110.Param.{u}) :
    Module.length (R_110 prm) (R_110 prm) = 2 := by
  rw [length_eq_of_ringEquiv (R_110EquivOpDual prm)]
  exact SkewSquareZero.length_op_dual_eq_two

/-- **`DIM_000004` right for `RING_000110`: global dimension `∞`.**  `R_110ᵐᵒᵖ ≅ Dual k`, whose
radical is a loop (`SkewSquareZero.globalDimension_dual_eq_top`); `R_110` is not right
Noetherian, so Walker's theorem does not apply on this side. -/
@[dart_ring_fact]
theorem R_110_globalDimension_op_eq (prm : R_110.Param.{u}) :
    globalDimension.{u} (R_110 prm)ᵐᵒᵖ = ⊤ := by
  have e : (R_110 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual prm.k :=
    (RingEquiv.op (R_110EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  rw [globalDimension_eq_of_ringEquiv e]
  exact SkewSquareZero.globalDimension_dual_eq_top

end DartLean
