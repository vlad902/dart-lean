module

public import DartLean.Slop.Rings.R_38.Subsets
public import DartLean.Slop.Rings.R_38.Def
public import DartLean.Slop.ChainConditions.UdimRingEquiv

@[expose] public section

namespace DartLean

/-! ## Composition length of `R_38` (DaRT's `DIM_000002`)

The composition lengths are **left `2`, right `n + 1`**, proved here.

Both cells transport through `R_38EquivOpDual : R_38 prm ≃+* (Dual k)ᵐᵒᵖ`
(`DartLean/Slop/Rings/R_38/Def.lean`) to the general field-and-twist computations of
`DartLean/Slop/Idealization/SkewSquareZeroLength.lean`:

* **left.** `R_38 prm ≃+* (Dual k)ᵐᵒᵖ`, and `(Dual k)ᵐᵒᵖ` has composition length `2` over itself
  for *any* field `k` and twist (`SkewSquareZero.length_op_dual_eq_two`) — the chain
  `0 ⊂ (x) ⊂ R`.
* **right.** `(R_38 prm)ᵐᵒᵖ ≃+* Dual k`, and `Dual k` has composition length `[k : σ(k)] + 1`
  over itself once `[k : σ(k)] < ∞` (`SkewSquareZero.length_dual_eq`), which is DaRT's
  `n + 1` (`R_38.Param.n`). -/

/-- **`RING_000038`'s left composition length is `2`**: the composition series is
`0 ⊂ (x) ⊂ R`. -/
@[dart_ring_fact]
theorem R_38_length_eq (prm : R_38.Param.{u}) :
    Module.length (R_38 prm) (R_38 prm) = 2 := by
  rw [length_eq_of_ringEquiv (R_38EquivOpDual prm)]
  exact SkewSquareZero.length_op_dual_eq_two

/-- **`RING_000038`'s right composition length is `n + 1`**: the radical `(x)` has length `n`,
and the top factor `R/(x) ≅ k` adds one more step. -/
@[dart_ring_fact]
theorem R_38_length_op_eq (prm : R_38.Param.{u}) :
    Module.length (R_38 prm)ᵐᵒᵖ (R_38 prm)ᵐᵒᵖ = R_38.Param.n prm + 1 := by
  have e : (R_38 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual prm.k :=
    (RingEquiv.op (R_38EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  have hfr : FiniteDimensional ↥(SkewPolynomial.φ (R := prm.k)).fieldRange prm.k := by
    rw [iterateAction_phi_eq]; exact prm.finiteDimensional
  rw [length_eq_of_ringEquiv e, SkewSquareZero.length_dual_eq (k := prm.k), iterateAction_phi_eq]
  rfl

/-! ## Cardinality (DaRT's `DIM_000003`)

DaRT records `RING_000038` as `lacks` `PROP_000043` (finite) with recorded `DIM_000003 = ℵ₀`.
`k` is only assumed countable (`R_38.Param`), but `1 < [k : σ(k)] < ∞` forces `k` infinite: a
finite field's endomorphisms are automatically bijective
(`infinite_of_endo_not_surjective`), so a non-surjective one (`not_surjective_of_one_lt_finrank`)
refutes finiteness. -/

/-- **DART's recorded cardinality `ℵ₀` for `RING_000038`.**  Transports through
`R_38EquivOpDual` to `SkewSquareZero.card_dual_eq_aleph0`, `k` being countable (`Param`) and
infinite (just above). -/
@[dart_ring_fact]
theorem R_38_card_eq (prm : R_38.Param.{u}) : Cardinal.mk (R_38 prm) = Cardinal.aleph0 := by
  have hns : ¬ Function.Surjective prm.σ := by
    have h := SkewSquareZero.not_surjective_of_one_lt_finrank (k := prm.k)
      (by rw [iterateAction_phi_eq]; exact prm.one_lt_finrank)
    rwa [iterateAction_phi_eq] at h
  have hinf : Infinite prm.k := infinite_of_endo_not_surjective hns
  rw [Cardinal.mk_congr (R_38EquivOpDual prm).toEquiv,
    show Cardinal.mk (SkewSquareZero.Dual prm.k)ᵐᵒᵖ = Cardinal.mk (SkewSquareZero.Dual prm.k) from
      Cardinal.mk_congr MulOpposite.opEquiv.symm]
  exact SkewSquareZero.card_dual_eq_aleph0

/-- **`RING_000038` has Loewy length `2` on the left** (`DIM_000007`): `R_38 ≅ (Dual k)ᵐᵒᵖ`, local
with `J² = 0 ≠ J` (`SkewSquareZero.loewyLengthLeft_eq_two_of_equivOpDual`). -/
@[dart_ring_fact]
theorem R_38_loewyLength_eq (prm : R_38.Param.{u}) : loewyLengthLeft (R_38 prm) = 2 :=
  SkewSquareZero.loewyLengthLeft_eq_two_of_equivOpDual (R_38EquivOpDual prm)

/-- **`RING_000038` has Loewy length `2` on the right** (`DIM_000007`). -/
@[dart_ring_fact]
theorem R_38_loewyLength_op_eq (prm : R_38.Param.{u}) : loewyLengthLeft (R_38 prm)ᵐᵒᵖ = 2 :=
  SkewSquareZero.loewyLengthRight_eq_two_of_equivOpDual (R_38EquivOpDual prm)

/-- `R_38` has a nonzero nonunit: the nilpotent element corresponding to `x`. -/
theorem R_38_exists_ne_zero_not_isUnit (prm : R_38.Param.{u}) :
    ∃ x : R_38 prm, x ≠ 0 ∧ ¬ IsUnit x := by
  set x : R_38 prm := (R_38EquivOpDual prm).symm (MulOpposite.op (SkewSquareZero.pair 0 1))
    with hx
  have hne : x ≠ 0 := by
    intro h
    have := congrArg (R_38EquivOpDual prm) h
    rw [hx, RingEquiv.apply_symm_apply, map_zero] at this
    have h3 : (SkewSquareZero.pair 0 1 : SkewSquareZero.Dual prm.k) = 0 :=
      MulOpposite.op_injective this
    exact one_ne_zero (α := prm.k) (congrArg TrivSqZeroExt.snd h3)
  have hnil : IsNilpotent x := (R_38_mem_nilpotents_iff prm x).mpr (by
    rw [hx, RingEquiv.apply_symm_apply]; rfl)
  exact exists_ne_zero_not_isUnit_of_isNilpotent hnil hne

/-- **`DIM_000004` left for `RING_000038`: global dimension `∞`.** A left Artinian local ring with
`J ≠ 0` has infinite global dimension (Walker; Chatters–Hajarnavis 10.6). -/
@[dart_ring_fact]
theorem R_38_globalDimension_eq (prm : R_38.Param.{u}) :
    globalDimension.{u} (R_38 prm) = ⊤ := by
  have : IsArtinianRing (R_38 prm) := P_63_left_R_38 prm
  have : IsLocalRing (R_38 prm) := P_23_R_38 prm
  exact globalDimension_eq_top_of_isArtinianRing_of_isLocalRing _ (R_38_exists_ne_zero_not_isUnit prm)

/-- **`DIM_000004` right for `RING_000038`: global dimension `∞`.** -/
@[dart_ring_fact]
theorem R_38_globalDimension_op_eq (prm : R_38.Param.{u}) :
    globalDimension.{u} (R_38 prm)ᵐᵒᵖ = ⊤ := by
  have : IsArtinianRing (R_38 prm)ᵐᵒᵖ := P_63_right_R_38 prm
  have : IsLocalRing (R_38 prm) := P_23_R_38 prm
  exact globalDimension_op_eq_top_of_isArtinianRing_op_of_isLocalRing _
    (R_38_exists_ne_zero_not_isUnit prm)

/-- **`DIM_000005` for `RING_000038`: weak global dimension `∞`** (left Noetherian). -/
@[dart_ring_fact]
theorem R_38_weakGlobalDim_eq (prm : R_38.Param.{u}) : weakGlobalDim (R_38 prm) = ⊤ := by
  have : IsArtinianRing (R_38 prm) := P_63_left_R_38 prm
  rw [← globalDimension_eq_weakGlobalDim]
  exact R_38_globalDimension_eq prm

/-- **`DIM_000006` right for `RING_000038`: uniform dimension `n = [k : σ(k)]`.**  `R_38ᵐᵒᵖ ≅
Dual k`, whose socle `0 ⊕ k` is a direct sum of `n` simple modules
(`SkewSquareZero.udim_dual_eq`). -/
@[dart_ring_fact]
theorem R_38_udim_op_eq (prm : R_38.Param.{u}) :
    udim (R_38 prm)ᵐᵒᵖ (R_38 prm)ᵐᵒᵖ = R_38.Param.n prm := by
  have e : (R_38 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual prm.k :=
    (RingEquiv.op (R_38EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  have hfr : FiniteDimensional ↥(SkewPolynomial.φ (R := prm.k)).fieldRange prm.k := by
    rw [iterateAction_phi_eq]; exact prm.finiteDimensional
  rw [udim_ringEquiv e, SkewSquareZero.udim_dual_eq (k := prm.k), iterateAction_phi_eq]
  rfl

end DartLean
