module

public import DartLean.RingProperties.P_1.Def
public import DartLean.Slop.Rings.R_13.Def
public import DartLean.Slop.RingProperties.P_163.Def
public import DartLean.Slop.RingProperties.P_178.Def
public import DartLean.Slop.Rings.R_14.Properties
public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.RingProperties.P_77.Def

@[expose] public section

/-! # `R_13`: ring-property facts

Proofs of `P_m` facts about `R_13` that are short enough to share one file. Longer proofs keep
their own `P_m.lean` in this directory. -/

namespace DartLean

section

/-- **`PROP_000001` ("commutative") fails for `RING_000013`.** -/
@[dart_ring_property]
theorem not_P_1_R_13 (prm : R_13.Param) : ¬ P_1 (R_13 prm) := by
  dsimp [P_1, R_13]
  exact UpperTri.not_isMulCommutative_UT prm.one_lt_n

end

section

/-- **`PROP_000034` ("2-primal") holds for `RING_000013`.**  `P_34_UT` (in `P_34/Meta.lean`):
every prime two-sided ideal of `T_n(F)` is completely prime, since `T_n(F)`'s strictly upper
triangular ideal is nil and the quotient `Fⁿ` is commutative. -/
@[dart_ring_property]
theorem P_34_R_13 (prm : R_13.Param.{u}) : P_34 (R_13 prm) := by
  dsimp [P_34]
  exact P_34_UT prm.n (by have := prm.one_lt_n; omega) prm.F

end

section

/-- **`RING_000013` is finite (`PROP_000043`).**  `T_n(F_q)` is a subtype of the finite matrix
type `Matrix (Fin n) (Fin n) F`.

DaRT's recorded cardinality `q^{n(n+1)/2}` (`DIM_000003`) is closed in `Dimension.lean`
(`R_13_card_eq`), via the counting equivalence `UpperTri.entryEquiv : UT n F ≃ₗ[F]
({(i, j) : i ≤ j} → F)`. -/
@[dart_ring_property]
theorem P_43_R_13 (prm : R_13.Param.{u}) : P_43 (R_13 prm) := by
  dsimp [P_43, R_13]
  infer_instance

end

section

/-! ### `PROP_000070` (hereditary) for `RING_000013`, both sides

DaRT records `has_on_left = has_on_right = True`, both directly input, with the reason
"Lam LMR pg 50".  Both come from `UpperTri.projective_ideal_UT`: every left ideal of `T_n(K)` is
projective, proved by filtering an arbitrary left ideal by the column-tail ideals and splitting
off one (uniserial, projective) column at a time.  The right-hand cell is the left-hand one
transported along the antidiagonal reflection `UpperTri.antiEquivOp : T_n(K) ≃+* T_n(K)ᵐᵒᵖ`. -/

/-- **`RING_000013` is left hereditary** (`PROP_000070`, `has_on_left`). -/
@[dart_ring_property]
theorem P_70_left_R_13 (prm : R_13.Param.{u}) : P_70.left (R_13 prm) :=
  UpperTri.projective_ideal_UT (K := prm.F) (m := prm.n)

/-- **`RING_000013` is right hereditary** (`PROP_000070`, `has_on_right`). -/
@[dart_ring_property]
theorem P_70_right_R_13 (prm : R_13.Param.{u}) : P_70.right (R_13 prm) :=
  P_70.well_defined (UpperTri.antiEquivOp prm.n prm.F) (P_70_left_R_13 prm)

end

section

/-! ### `PROP_000077` (serial) for `RING_000013`, both sides

DaRT records `has_on_left = has_on_right = True`, both directly input.  `T_n(K)` is the direct sum
of its `n` columns `R e_{jj}` (`UpperTri.iSupIndep_colIdeal`, `UpperTri.iSup_colIdeal_eq_top`),
and each column is uniserial: the left ideals inside `R e_{jj}` are exactly the flags `colFlag j i`
(`UpperTri.exists_colFlag_of_le_colIdeal`), which are linearly ordered
(`UpperTri.le_total_of_le_colIdeal`).  The right-hand cell is the left one transported along
`UpperTri.antiEquivOp`. -/

/-- **`RING_000013` is left serial** (`PROP_000077`, `has_on_left`). -/
@[dart_ring_property]
theorem P_77_left_R_13 (prm : R_13.Param.{u}) : P_77.left (R_13 prm) := by
  change P_77.left (UpperTri.UT prm.n prm.F)
  refine ⟨ULift (Fin prm.n), ?_⟩
  exact UpperTri.serial_data_UT prm.n prm.F Equiv.ulift

/-- **`RING_000013` is right serial** (`PROP_000077`, `has_on_right`). -/
@[dart_ring_property]
theorem P_77_right_R_13 (prm : R_13.Param.{u}) : P_77.right (R_13 prm) :=
  P_77.well_defined (UpperTri.antiEquivOp prm.n prm.F) (P_77_left_R_13 prm)

end

section

/-- **`RING_000013` (`T_n(F_q)`) is compressible** (`PROP_000144`), for every parameter:
`R_16.P_144_UT` holds for `T_m(K)` over any field. -/
@[dart_ring_property]
theorem P_144_R_13 (prm : R_13.Param.{u}) : P_144 (R_13 prm) :=
  R_16.P_144_UT prm.n prm.F

end

section

/-- **`PROP_000163` (involutive) holds for `RING_000013`.**  The antidiagonal reflection
`UpperTri.instStarRingUT` is a `StarRing` structure on `T_n(F)`. -/
@[dart_ring_property]
theorem P_163_R_13 (prm : R_13.Param.{u}) : P_163 (R_13 prm) := by
  dsimp [P_163]
  exact ⟨UpperTri.instStarRingUT⟩

end

section

/-- **`RING_000013` is subdirectly irreducible** (`PROP_000178`), for every parameter. -/
@[dart_ring_property]
theorem P_178_R_13 (prm : R_13.Param.{u}) : P_178 (R_13 prm) :=
  P_178_UT (K := prm.F) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_of_lt prm.one_lt_n))

end

end DartLean
