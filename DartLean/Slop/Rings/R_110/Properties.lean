module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_110.Def
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_76.Def
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist

@[expose] public section

/-! # `R_110`: ring-property facts

Proofs of `P_m` facts about `R_110` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000023` (local) holds for `RING_000110`**: `k[x; σ]/(x²) ≅ (Dual k)ᵐᵒᵖ`
(`R_110EquivOpDual`), `Dual k` is local (`instIsLocalRing_trivSqZeroExt`), the opposite of a
local ring is local, and locality transfers along a `RingEquiv`. -/
@[dart_ring_property]
theorem P_23_R_110 (prm : R_110.Param.{u}) : P_23 (R_110 prm) := by
  dsimp [P_23]
  exact IsLocalRing.of_surjective' (R_110EquivOpDual prm).symm.toRingHom
    (R_110EquivOpDual prm).symm.surjective

end

section

/-- **`RING_000110` is a PI ring (`PROP_000051`)**: every commutator of `Dual k` squares to zero
(`SkewSquareZero.comm_sq_zero`), so `Dual k` is PI; `P_51` is symmetric and `R_110 ≅ (Dual k)ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_51_R_110 (prm : R_110.Param.{u}) : P_51 (R_110 prm) := by
  have h : P_51 (SkewSquareZero.Dual prm.k) :=
    P51.P_51_of_comm_sq_zero fun x y => SkewSquareZero.comm_sq_zero x y
  exact P_51.well_defined (R_110EquivOpDual prm).symm
    (SymmetricRingProperty.symmetric_iff _ _ |>.mp h)

end

section

/-! ## `R_110 = k[x; σ]/(x²)` is left but not right Artinian (`PROP_000063`)

DaRT records `PROP_000063` for `RING_000110` as `has_on_left = true` and `has_on_right = false`,
both `input`, cited to `CITE_000295` (Rutter, *Rings with the principal extension property*).
Both cells are proved here, through
`R_110EquivOpDual : R_110 prm ≃+* (SkewSquareZero.Dual k)ᵐᵒᵖ`.

* **left.**  Three left ideals — `0`, `kx`, `R` — for any field and any twist
  (`SkewSquareZero.isArtinianRing_op_dual`).
* **right.**  `(R_110 prm)ᵐᵒᵖ ≅ Dual k`, whose left ideals are `⊤` together with the
  `σ(k)`-subspaces of `k`; the descending chain condition on those is `[k : σ(k)] < ∞`
  (`SkewSquareZero.isArtinianRing_dual_iff`), and this ring is defined by the index being
  infinite.  (This is the only difference from `RING_000038`, which has finite index `n` and is
  Artinian on both sides.) -/

@[dart_ring_property]
theorem P_63_left_R_110 (prm : R_110.Param.{u}) : P_63.left (R_110 prm) :=
  P_63.well_defined (R_110EquivOpDual prm).symm SkewSquareZero.isArtinianRing_op_dual

@[dart_ring_property]
theorem not_P_63_right_R_110 (prm : R_110.Param.{u}) : ¬ P_63.right (R_110 prm) := by
  intro h
  have e : (R_110 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual (R_110A prm) :=
    (RingEquiv.op (R_110EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  have hfd := SkewSquareZero.isArtinianRing_dual_iff.mp (P_63.well_defined e h)
  rw [phi_powersMulSemiringAction] at hfd
  exact prm.infinite_index hfd

end

section

/-! ## `R_110 = k[x; σ]/(x²)` is uniserial on the left (`PROP_000076`)

Through `R_110EquivOpDual : R_110 prm ≃+* (SkewSquareZero.Dual k)ᵐᵒᵖ`: the left ideals of
`(Dual k)ᵐᵒᵖ` are exactly `0 ⊆ kx ⊆ R` (`SkewSquareZero.op_ideal_total`), since `a + bx` with
`a ≠ 0` is a unit and `R·bx = kx` for `b ≠ 0`.  This is the mirror of `P_76_right_R_40`. -/

@[dart_ring_property]
theorem P_76_left_R_110 (prm : R_110.Param.{u}) : P_76.left (R_110 prm) :=
  P_76.well_defined (R_110EquivOpDual prm).symm SkewSquareZero.op_ideal_total

end

end DartLean
