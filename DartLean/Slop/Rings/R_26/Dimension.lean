module

public import DartLean.Slop.Rings.R_26.Subsets
public import DartLean.Slop.Matrix.MatrixRowsDims
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.GlobalDimensionSymmetric
public import DartLean.Slop.Socle.LoewyLocal
public import DartLean.Slop.RingProperties.P_24.Meta
public import DartLean.Slop.RingTheorems.T_96
public import DartLean.Slop.RingTheorems.T_100032

@[expose] public section

namespace DartLean

universe u

/-- **`#R_26 = ℵ₀`** (DART `DIM_000003`): `M₂(R_110)` is countably infinite. -/
@[dart_ring_fact]
theorem R_26_card_eq (prm : R_26.Param.{u}) : Cardinal.mk (R_26 prm) = Cardinal.aleph0 :=
  Cardinal.mk_eq_aleph0 _

/-- **`DIM_000002` (left) for `RING_000026`: composition length `4`.**  The left ideals of
`M₂(R)` correspond to the submodules of `R²` (`MatrixRows.length_matrix`), and `R_110` has left
length `2` (`R_110_length_eq`). -/
@[dart_ring_fact]
theorem R_26_length_eq (prm : R_26.Param.{u}) :
    Module.length (R_26 prm) (R_26 prm) = 4 := by
  change Module.length (Matrix (Fin 2) (Fin 2) (R_110 prm)) (Matrix (Fin 2) (Fin 2) (R_110 prm))
    = 4
  rw [MatrixRows.length_matrix, R_110_length_eq]
  rfl

/-- `R_110` has infinite weak global dimension: it is left Artinian, hence left Noetherian, so its
weak global dimension is its left global dimension `∞` (`R_110_globalDimension_eq`). -/
theorem R_110_weakGlobalDim_eq (prm : R_110.Param.{u}) : weakGlobalDim (R_110 prm) = ⊤ := by
  have : IsArtinianRing (R_110 prm) := P_63_left_R_110 prm
  rw [← globalDimension_eq_weakGlobalDim, R_110_globalDimension_eq]

/-- **`DIM_000005` for `RING_000026`: weak global dimension `∞`**
(`MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top`).  Both global dimensions are then `∞`
(`T_100457`). -/
@[dart_ring_fact]
theorem R_26_weakGlobalDim_eq (prm : R_26.Param.{u}) : weakGlobalDim (R_26 prm) = ⊤ :=
  MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top (ι := Fin 2) (R_110_weakGlobalDim_eq prm)

/-- `R_110` is left uniform: its left ideals form a chain (`P_76_left_R_110`). -/
theorem R_110_P_105_left (prm : R_110.Param.{u}) : P_105.left (R_110 prm) :=
  ⟨inferInstance, fun I J hI hJ => by
    rcases P_76_left_R_110 prm I J with h | h
    · rwa [inf_eq_left.mpr h]
    · rwa [inf_eq_right.mpr h]⟩

/-- **`DIM_000006` (left) for `RING_000026`: uniform dimension `2`**
(`MatrixRows.udim_matrix`, `udim R_110 = 1` on the left). -/
@[dart_ring_fact]
theorem R_26_udim_eq (prm : R_26.Param.{u}) : udim (R_26 prm) (R_26 prm) = 2 := by
  have h1 : udim (R_110 prm) (R_110 prm) = 1 := T_100032.mp (R_110_P_105_left prm)
  have hfin : HasFiniteUniformDimension (R_110 prm) (R_110 prm) :=
    udim_lt_top_iff.mp (by rw [h1]; exact ENat.one_lt_top)
  change udim (Matrix (Fin 2) (Fin 2) (R_110 prm)) (Matrix (Fin 2) (Fin 2) (R_110 prm)) = 2
  rw [MatrixRows.udim_matrix _ hfin 2, h1]
  rfl

/-- `M₂(R_110)` is semilocal (`MP_2_P_24`; `R_110` is local). -/
theorem P_24_R_26 (prm : R_26.Param.{u}) : P_24 (R_26 prm) :=
  MP_2_P_24 2 two_pos (T_96 (P_23_R_110 prm)).1

theorem R_26_jacobson_mul_eq_bot (prm : R_26.Param.{u}) :
    Ring.jacobson (R_26 prm) * Ring.jacobson (R_26 prm) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.mul_le.mpr fun X hX Y hY => ?_)
  rw [R_26_mem_jacobson_iff] at hX hY
  rw [Ideal.mem_bot]
  exact R_110.mapMatrix_mul_eq_zero prm (X := X) (Y := Y)
    (Matrix.ext fun i j => hX i j) (Matrix.ext fun i j => hY i j)

theorem R_26_jacobson_ne_bot (prm : R_26.Param.{u}) : Ring.jacobson (R_26 prm) ≠ ⊥ := by
  intro h
  obtain ⟨x, hx0, hx⟩ : ∃ x : R_110 prm, x ≠ 0 ∧ x ∈ Ring.jacobson (R_110 prm) := by
    by_contra hc
    push Not at hc
    exact SkewSquareZero.jacobson_ne_bot_of_equivOpDual (R_110EquivOpDual prm)
      (eq_bot_iff.mpr fun y hy => (Ideal.mem_bot).mpr (by_contra fun hy0 => hc y hy0 hy))
  have hmem : (Matrix.of fun _ _ => x : R_26 prm) ∈ Ring.jacobson (R_26 prm) := by
    rw [R_26_mem_jacobson_iff]
    intro i j
    exact (R_110_mem_jacobson_iff prm x).mp hx
  rw [h, Ideal.mem_bot] at hmem
  exact hx0 (congrFun (congrFun hmem 0) 0)

/-- **`DIM_000007` (left) for `RING_000026`: Loewy length `2`** (`J² = 0 ≠ J`, `R/J` semisimple). -/
@[dart_ring_fact]
theorem R_26_loewyLength_eq (prm : R_26.Param.{u}) : loewyLengthLeft (R_26 prm) = 2 := by
  have := isSemisimpleRing_quotient_jacobson_of_P_24 (P_24_R_26 prm)
  exact loewyLengthLeft_eq_two_of_semisimple_quotient
    (by rw [jacobson_sq_eq_mul]; exact R_26_jacobson_mul_eq_bot prm) (R_26_jacobson_ne_bot prm)

/-- **`DIM_000007` (right) for `RING_000026`: Loewy length `2`** (`loewyLengthRight_eq_two_of_P_24`). -/
@[dart_ring_fact]
theorem R_26_loewyLength_op_eq (prm : R_26.Param.{u}) : loewyLengthLeft (R_26 prm)ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_P_24 (P_24_R_26 prm)
    (by rw [jacobson_sq_eq_mul]; exact R_26_jacobson_mul_eq_bot prm) (R_26_jacobson_ne_bot prm)

end DartLean
