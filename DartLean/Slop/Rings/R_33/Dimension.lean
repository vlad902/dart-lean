module

public import DartLean.Slop.Rings.R_33.Def
public import DartLean.Slop.Dimension.GlobalDimension
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_33.P_generated
public import DartLean.Slop.RingTheorems.T_141
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

section

/-- `R_33` is infinite: `ℤ → R_33` is injective (`R_33_algebraMap_injective`). -/
theorem R_33_infinite : Infinite R_33 :=
  Infinite.of_injective (algebraMap ℤ R_33) R_33_algebraMap_injective


end

open Cardinal

/-- `ringKrullDim R_33 = 1`: `≤ 1` from `Ring.DimensionLEOne` (via `Ring.krullDimLE_iff`), and
`≥ 1` (i.e. not `≤ 0`) because a domain of dimension `≤ 0` is a field
(`Ring.KrullDimLE.isField_of_isDomain`), while `R_33` is not (`R_33_not_isField`). -/
@[dart_ring_fact]
theorem R_33_krullDim_eq : ringClassicalKrullDim R_33 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_33_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R_33 ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-- DART's `DIM_000003` (cardinality) for `RING_000033` (the ring of all algebraic integers):
**`ℵ₀`**.  `R_33 = integralClosure ℤ ℂ` is countable (`P_149_R_33`: an algebraic extension of a
countable ring is countable) and infinite (it contains `ℤ`). -/
@[dart_ring_fact]
theorem R_33_card_eq : Cardinal.mk R_33 = Cardinal.aleph0 := by
  have : Countable R_33 := P_149_R_33
  have : Infinite R_33 := R_33_infinite
  exact Cardinal.mk_eq_aleph0 R_33

/-- DART's `DIM_000003` (cardinality) for `RING_000033`, **right** cell: also `ℵ₀`.
`MulOpposite.opEquiv` is a bijection `R_33 ≃ R_33ᵐᵒᵖ`, so the two DART cells agree. -/
@[dart_ring_fact]
theorem R_33_card_op_eq : Cardinal.mk R_33ᵐᵒᵖ = Cardinal.aleph0 := by
  rw [Cardinal.mk_congr (MulOpposite.opEquiv (α := R_33)).symm]
  exact R_33_card_eq

/-! ## `DIM_000005` (weak global dimension) for `RING_000033`

`R_33`, the ring of all algebraic integers, is a **Bézout domain** (`R_33_isBezout`) that is not a
field (`R_33_not_isField`: `1/2` is not an algebraic integer), so its weak global dimension is
exactly `1` — `≤ 1` because every submodule of a free module over a Bézout domain is torsion
free, hence flat (`weakGlobalDim_le_one_of_isBezout`, Stacks 0539), and `≠ 0` because a
commutative domain of weak dimension `0` is von Neumann regular, hence a field.

`R_33` is *not* hereditary (a hereditary domain is Dedekind, hence Noetherian, and `R_33` is
not), so the `weakGlobalDim ≤ globalDimension` route used for most `DIM_000005` cells is unavailable
here; the Bézout route is the only one.  DART's `DIM_000004` (global dimension) for this ring is
a separate question and is not settled here.

Both DART cells are `1`: `R_33` is commutative, so `R_33ᵐᵒᵖ` is again a Bézout domain that is not
a field (`P_68_right_R_33`).
-/

/-- DART's `DIM_000005` (weak global dimension) for `RING_000033`: **`1`**, left cell. -/
@[dart_ring_fact]
theorem R_33_weakGlobalDim_eq : weakGlobalDim R_33 = 1 :=
  weakGlobalDim_eq_one_of_isBezout_of_not_isField R_33 R_33_not_isField

/-- DART's `DIM_000005` (weak global dimension) for `RING_000033`: **`1`**, right cell. -/
@[dart_ring_fact]
theorem R_33_weakGlobalDim_op_eq : weakGlobalDim R_33ᵐᵒᵖ = 1 := by
  obtain ⟨hdom, hbez⟩ := P_68_right_R_33
  exact weakGlobalDim_eq_one_of_isBezout_of_not_isField R_33ᵐᵒᵖ
    (fun h => R_33_not_isField ((RingEquiv.toOpposite R_33).toMulEquiv.isField h))

/-- DART's `DIM_000002` (composition length) for `RING_000033`: `∞`.  `R_33` is a
commutative ring of nonzero Krull dimension (`R_33_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_33_length_eq : Module.length R_33 R_33 = ⊤ := by
  have hnt : Nontrivial R_33 := by unfold R_33; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_33_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000033`, **right** value: `∞`.
`R_33` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_33_length_op_eq : Module.length R_33ᵐᵒᵖ R_33ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_33]; exact R_33_length_eq


/-- DART `DIM_000004` (left) for `RING_000033`: **`2`**.  `R_33` is a countable Bezout domain,
hence semihereditary (`T_186`, `T_141`), so every ideal is a countable union of a chain of
finitely generated projective ideals and has `pd ≤ 1` (`gl.dim ≤ 2`); it is not Noetherian, hence
not Dedekind, hence not hereditary (`gl.dim ≥ 2`). -/
@[dart_ring_fact]
theorem R_33_globalDimension_eq : globalDimension.{0} R_33 = 2 := by
  have : Countable R_33 := Cardinal.mk_le_aleph0_iff.mp R_33_card_eq.le
  exact globalDimension_eq_two_of_countable_of_not_P_111
    (T_141 (T_186.mp P_68_left_R_33).2).1 (not_P_111_of_not_P_64_left not_P_64_left_R_33)

end DartLean
