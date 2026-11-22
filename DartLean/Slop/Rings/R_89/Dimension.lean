module

public import DartLean.Slop.Rings.R_89.Properties
public import DartLean.Slop.Rings.R_89.Def
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.GlobalDimReduced
public import DartLean.Slop.Rings.R_89.P_116
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import Mathlib.Algebra.Order.Field.Power
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Inv
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

namespace DartLean

section

/-- `ℚ[t², t³]` is infinite: it is a nontrivial `ℚ`-algebra. -/
theorem R_89_infinite : Infinite R_89 :=
  Infinite.of_injective (algebraMap ℚ R_89) (algebraMap ℚ R_89).injective

end

open Polynomial

/-- Dimension `1`: `≤ 1` is `R_89_dimensionLEOne` (lying over `ℚ[t]`) via `Ring.krullDimLE_iff`,
and `≥ 1` because a domain of dimension `≤ 0` is a field, which `ℚ[t², t³]` is not. -/
@[dart_ring_fact]
theorem R_89_krullDim_eq : ringClassicalKrullDim R_89 = 1 := by
  rw [ringClassicalKrullDim_eq_ringKrullDim]
  refine eq_of_le_of_not_lt ?_ fun h' ↦ R_89_not_isField ?_
  · rw [← Nat.cast_one, ← Ring.krullDimLE_iff]
    infer_instance
  · have h'' : ringKrullDim R_89 ≤ 0 := Order.le_of_lt_succ h'
    rw [← Nat.cast_zero, ← Ring.krullDimLE_iff] at h''
    exact Ring.KrullDimLE.isField_of_isDomain

/-- DART's `DIM_000003` (cardinality) for `RING_000089` (`ℚ[x,y]/(x²-y³) ≅ ℚ[t²,t³]`):
**`ℵ₀`**.  Countable by `P_149_R_89`; infinite by `R_89_infinite`. -/
@[dart_ring_fact]
theorem R_89_card_eq : Cardinal.mk R_89 = Cardinal.aleph0 := by
  have hc : Countable R_89 := P_149_R_89
  have hi : Infinite R_89 := R_89_infinite
  exact Cardinal.mk_eq_aleph0 R_89

/-- DART's `DIM_000002` (composition length) for `RING_000089`: `∞`.  `R_89` is a
commutative ring of nonzero Krull dimension (`R_89_krullDim_eq`), hence not Artinian
(Hopkins–Levitzki). -/
@[dart_ring_fact]
theorem R_89_length_eq : Module.length R_89 R_89 = ⊤ := by
  have hnt : Nontrivial R_89 := by unfold R_89; infer_instance
  exact length_self_eq_top_of_ringKrullDim_ne_zero (by rw [((ringClassicalKrullDim_eq_ringKrullDim _).symm.trans R_89_krullDim_eq)]; norm_num)

/-- DART's `DIM_000002` (composition length) for `RING_000089`, **right** value: `∞`.
`R_89` is commutative, so DART's two cells agree (`length_op_eq_length`). -/
@[dart_ring_fact]
theorem R_89_length_op_eq : Module.length R_89ᵐᵒᵖ R_89ᵐᵒᵖ = ⊤ := by
  rw [length_op_eq_length R_89]; exact R_89_length_eq

/-- DART `DIM_000004` (left) for `RING_000089`: **`∞`**.  A commutative Noetherian ring that is
not regular has infinite global dimension (Serre). -/
@[dart_ring_fact]
theorem R_89_globalDimension_eq : globalDimension.{0} R_89 = ⊤ := by
  have : IsNoetherianRing R_89 := P_64_left_R_89
  exact globalDimension_eq_top_of_not_P_116 not_P_116_R_89

/-- DART `DIM_000005` for `RING_000089`: **`∞`** (Noetherian, so `w.gl.dim = gl.dim`). -/
@[dart_ring_fact]
theorem R_89_weakGlobalDim_eq : weakGlobalDim R_89 = ⊤ := by
  have : IsNoetherianRing R_89 := P_64_left_R_89
  exact weakGlobalDim_eq_top_of_not_P_116 not_P_116_R_89

end DartLean
