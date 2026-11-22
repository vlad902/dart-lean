module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_161.Def
public import DartLean.RingProperties.P_3.Def
public import DartLean.Slop.Rings.R_161.RankCompletionSimple
public import DartLean.RingProperties.P_63.Def
public import DartLean.Slop.Rings.R_161.Chain
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Injectivity.SelfInjectiveOrthogonal

@[expose] public section

/-! # `R_161`: ring-property facts

Proofs of `P_m` facts about `R_161` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-! ### `RING_000161` is simple (`PROP_000003`)

DaRT records `has_on_left = has_on_right = true` (citation: K. R. Goodearl, *Simple
self-injective rings need not be artinian*, Comm. Algebra **2** (1974) 83–89).

The normalized rank on `lim→ M_{n_v}(D)` satisfies Goodearl's extreme-point criterion
(*Von Neumann Regular Rings* 19.16(c), p. 291, with `α = 1`: `RankCompletion.exists_Nlim_corner`,
linear algebra in `M_n(D)`), so its completion `RC k D` has only trivial central idempotents
(19.14 (b), `RankCompletion.central_idempotent_RC`) and is simple (19.14 (a); here routed through
Goodearl 9.25, `isSimpleRing_of_isCSRing_of_directlyIrreducible`: regular, self-injective (19.7),
directly finite).  Simplicity passes to the opposite ring `R_161 prm`. -/



universe u

/-- `PROP_000003` (simple) holds for `RING_000161`. -/
@[dart_ring_property]
theorem P_3_R_161 (prm : R_161.Param.{u}) : P_3 (R_161 prm) :=
  P_3.symmetric (R := RankCompletion.RC prm.k prm.D) (RankCompletion.isSimpleRing_RC prm.k prm.D)

end

section

/-- DART records `PROP_000014` (von Neumann regular) as **true** for `RING_000161`.

The rank-metric completion `RC prm.k prm.D` of `lim→ M_{n_v}(D)` is regular (Goodearl,
*Von Neumann Regular Rings*, Theorem 19.6(a), p. 284; `RankCompletion.isVonNeumannRegular_RC`),
and regularity is left-right symmetric (`P_14.symmetric`), so it passes to the opposite ring
`R_161 prm`. -/
@[dart_ring_property]
theorem P_14_R_161 (prm : R_161.Param) : P_14 (R_161 prm) :=
  P_14.symmetric (R := RankCompletion.RC prm.k prm.D)
    (RankCompletion.isVonNeumannRegular_RC prm.k prm.D)

end

section

/-! ### `RING_000161` is not Artinian on either side (`PROP_000063`)

DaRT records `has_on_left = has_on_right = false` (Goodearl 1974: the ring is simple,
self-injective and **not** Artinian — the point of the example).

`RC k D` contains the strictly descending chain of idempotents `F v = ι v (E_v)`
(`R_161.F`, ranks `1 / n_v`), so its principal left ideals `RC · F v` and its principal right
ideals `F v · RC` both descend strictly (`not_isArtinianRing_of_chain`,
`not_isArtinianRing_op_of_chain`).  `R_161 prm = (RC k D)ᵐᵒᵖ`. -/



universe u

/-- `PROP_000063` (Artinian) fails on the left for `RING_000161`. -/
@[dart_ring_property]
theorem not_P_63_left_R_161 (prm : R_161.Param.{u}) : ¬ P_63.left (R_161 prm) :=
  not_isArtinianRing_op_of_chain (R_161.F_idem prm) (R_161.F_succ_mul prm)
    (R_161.F_mul_succ prm) (R_161.F_ne_succ prm)

/-- `PROP_000063` (Artinian) fails on the right for `RING_000161`. -/
@[dart_ring_property]
theorem not_P_63_right_R_161 (prm : R_161.Param.{u}) : ¬ P_63.right (R_161 prm) := fun h ↦
  not_isArtinianRing_of_chain (R_161.F_idem prm) (R_161.F_succ_mul prm) (R_161.F_mul_succ prm)
    (R_161.F_ne_succ prm)
    (P_63.well_defined (RingEquiv.opOp (RankCompletion.RC prm.k prm.D)).symm h)

end

section

/-! ### `RING_000161` is self-injective on both sides (`PROP_000080`)

DaRT records `has_on_left = has_on_right = true` (citation: K. R. Goodearl, *Simple
self-injective rings need not be artinian*, Comm. Algebra **2** (1974) 83–89).

`RC k D` is the rank-metric completion of the regular ring `lim→ M_{n_v}(D)` with respect to the
rank function `Nlim`, so it is right and left self-injective by **Goodearl, *Von Neumann Regular
Rings*, Theorem 19.7** (p. 285; abstractly `PseudoRankFunction.injective_completion`,
`DartLean/Slop/Regular/RankFunctionCompletion.lean`; here `RankCompletion.injective_RC`,
`RankCompletion.injective_RC_op`).  Since `R_161 prm = (RC k D)ᵐᵒᵖ`, its left self-injectivity is
the right self-injectivity of `RC`, and conversely (through `RingEquiv.opOp`). -/



universe u

/-- `PROP_000080` (self-injective) holds on the left for `RING_000161`. -/
@[dart_ring_property]
theorem P_80_left_R_161 (prm : R_161.Param.{u}) : P_80.left (R_161 prm) :=
  RankCompletion.injective_RC_op prm.k prm.D

/-- `PROP_000080` (self-injective) holds on the right for `RING_000161`. -/
@[dart_ring_property]
theorem P_80_right_R_161 (prm : R_161.Param.{u}) : P_80.right (R_161 prm) :=
  P_80.well_defined (RingEquiv.opOp (RankCompletion.RC prm.k prm.D))
    (RankCompletion.injective_RC prm.k prm.D)

end

end DartLean
