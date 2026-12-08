module

public import DartLean.RingProperties.P_23.Def
public import DartLean.Slop.Rings.R_38.Def
public import DartLean.Slop.Idealization.TrivSqZeroExtLocal
public import DartLean.Slop.PI.PICommutatorSquare
public import DartLean.Slop.TauCetiBridge.SkewPolynomialTwist

@[expose] public section

/-! # `R_38`: ring-property facts

Proofs of `P_m` facts about `R_38` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000023` (local) holds for `RING_000038`**: `k[x; σ]/(x²) ≅ (Dual k)ᵐᵒᵖ`
(`R_38EquivOpDual`), `Dual k` is local (`instIsLocalRing_trivSqZeroExt`, `k[x;σ]/(x²)` being a
trivial square-zero extension of `k`), the opposite of a local ring is local, and locality
transfers along a `RingEquiv`. -/
@[dart_ring_property]
theorem P_23_R_38 (prm : R_38.Param.{u}) : P_23 (R_38 prm) := by
  dsimp [P_23]
  exact IsLocalRing.of_surjective' (R_38EquivOpDual prm).symm.toRingHom
    (R_38EquivOpDual prm).symm.surjective

end

section

/-- **`PROP_000051` (polynomial identity) holds for `RING_000038`**: every commutator lies in
`kx` and squares to zero, so `(xy - yx)² = 0` is an identity.  Transported through
`R_38EquivOpDual : R_38 prm ≃+* (Dual k)ᵐᵒᵖ`. -/
@[dart_ring_property]
theorem P_51_R_38 (prm : R_38.Param.{u}) : P_51 (R_38 prm) := by
  refine P51.P_51_of_comm_sq_zero fun x y => ?_
  apply (R_38EquivOpDual prm).injective
  have h := SkewSquareZero.comm_sq_zero (R := prm.k) (MulOpposite.unop (R_38EquivOpDual prm y))
    (MulOpposite.unop (R_38EquivOpDual prm x))
  apply MulOpposite.unop_injective
  simp only [map_mul, map_sub, map_zero, MulOpposite.unop_mul, MulOpposite.unop_sub,
    MulOpposite.unop_zero]
  simpa using h

end

section

/-! ## `R_38 = k[x; σ]/(x²)` is Artinian on both sides (`PROP_000063`)

DaRT records `PROP_000063` for `RING_000038` as `has_on_left = true` ("Left composition length
2") *and* `has_on_right = true` ("Left composition length n+1"), the whole point of the entry
being that the two composition lengths differ while both are finite.  Both cells are proved here.

Through `R_38EquivOpDual : R_38 prm ≃+* (Dual k)ᵐᵒᵖ` (`DartLean/Slop/Idealization/SkewSquareZero.lean`):

* **left.**  `(Dual k)ᵐᵒᵖ` has exactly three left ideals — `0`, `(x)` and the whole ring — for
  *any* field `k` and any twist (`SkewSquareZero.op_ideal_cases`), so its ideal lattice is finite
  and a fortiori Artinian.  This is DaRT's "left composition length 2".
* **right.**  `(R_38 prm)ᵐᵒᵖ ≅ Dual k = (k × k, (a,b)(c,d) = (ac, σ(a)d + bc))`, whose left ideals
  are `⊤` together with the `σ(k)`-subspaces of `k` (`SkewSquareZero.isArtinianRing_dual_iff`).
  The descending chain condition on those is exactly `[k : σ(k)] < ∞`, which is DaRT's hypothesis
  `∞ > n`; the resulting length is `n + 1`, DaRT's "left composition length n+1". -/

@[dart_ring_property]
theorem P_63_left_R_38 (prm : R_38.Param.{u}) : P_63.left (R_38 prm) :=
  P_63.well_defined (R_38EquivOpDual prm).symm SkewSquareZero.isArtinianRing_op_dual

@[dart_ring_property]
theorem P_63_right_R_38 (prm : R_38.Param.{u}) : P_63.right (R_38 prm) := by
  have e : (R_38 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual prm.k :=
    (RingEquiv.op (R_38EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  refine P_63.well_defined e.symm (SkewSquareZero.isArtinianRing_dual_iff.mpr ?_)
  rw [phi_powersMulSemiringAction]
  exact prm.finiteDimensional

end

section

/-! ## `R_38 = k[x; σ]/(x²)` is uniserial on the left only (`PROP_000076`)

DaRT records `PROP_000076` for `RING_000038` as `has_on_left = true` ("The ring has exactly three
left ideals") and `has_on_right = false` (derived from Logic 72).  Both cells are proved here.

Through `R_38EquivOpDual : R_38 prm ≃+* (Dual k)ᵐᵒᵖ`:

* **left.**  `SkewSquareZero.op_ideal_cases`: the left ideals of `k[x; σ]/(x²)` are `0`, `kx` and
  the whole ring — three of them, for *any* field `k` and *any* twist, so DaRT's reason does not
  secretly use `n = 2`; the left ideal lattice is a chain.
* **right.**  The right ideals are the `σ(k)`-subspaces of `kx` (plus the ring), and DaRT's
  hypothesis `n = [k : σ(k)] > 1` supplies `v ∉ σ(k)`, whence the two incomparable right ideals
  `σ(k)x` and `σ(k)vx` (`SkewSquareZero.not_dual_ideal_total`). -/

@[dart_ring_property]
theorem P_76_left_R_38 (prm : R_38.Param.{u}) : P_76.left (R_38 prm) :=
  P_76.well_defined (R_38EquivOpDual prm).symm SkewSquareZero.op_ideal_total

@[dart_ring_property]
theorem not_P_76_right_R_38 (prm : R_38.Param.{u}) : ¬ P_76.right (R_38 prm) := by
  intro h
  have e : (R_38 prm)ᵐᵒᵖ ≃+* SkewSquareZero.Dual prm.k :=
    (RingEquiv.op (R_38EquivOpDual prm)).trans (RingEquiv.opOp _).symm
  refine SkewSquareZero.not_dual_ideal_total ?_ (P_76.well_defined e h)
  refine SkewSquareZero.not_surjective_of_one_lt_finrank ?_
  rw [phi_powersMulSemiringAction]
  exact prm.one_lt_finrank

end

end DartLean
