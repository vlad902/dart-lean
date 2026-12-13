module

public import DartLean.Slop.Rings.R_40.Def
public import DartLean.Slop.Rings.R_54.Dimension
public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.MatrixWeakGlobalDim
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.RingTheorems.T_100456
public import DartLean.Slop.RingTheorems.T_100032
public import DartLean.Slop.Matrix.MatrixRowsDims
public import DartLean.Slop.Rings.R_54.Properties

@[expose] public section

open Cardinal

namespace DartLean

/-- `DIM_000003` for `RING_000040`: `#M₂(R_54) = #R_54 = ℵ₀`. -/
@[dart_ring_fact]
theorem R_40_card_eq : Cardinal.mk R_40 = ℵ₀ := by
  have : Infinite R_54 := by
    rw [Cardinal.infinite_iff, R_54_card_eq]
  change #(Matrix (Fin 2) (Fin 2) R_54) = _
  rw [mk_matrix_fin_eq 2 two_ne_zero, R_54_card_eq]

/-- **`DIM_000001` for `RING_000040`: classical Krull dimension `1`.** `dim M₂(S) = dim S`
(`ringClassicalKrullDim_matrix`) and `dim R_54 = 1` (`R_54_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_40_krullDim_eq : ringClassicalKrullDim R_40 = 1 := by
  change ringClassicalKrullDim (Matrix (Fin 2) (Fin 2) R_54) = 1
  rw [ringClassicalKrullDim_matrix, R_54_krullDim_eq]

/-- The ideals of `R_54` form a chain, so the ideal lattice is distributive. -/
theorem R_54.ideal_distrib (I J K : Ideal R_54) : I ⊓ (J ⊔ K) = I ⊓ J ⊔ I ⊓ K := by
  rcases R_54.chain J K with h | h
  · rw [sup_eq_right.mpr h, sup_eq_right.mpr (inf_le_inf_left I h)]
  · rw [sup_eq_left.mpr h, sup_eq_left.mpr (inf_le_inf_left I h)]

/-- `R_54` is not reduced: `inr [1/2]` is a nonzero nilpotent. -/
theorem R_54.not_isReduced : ¬ IsReduced R_54 := fun h =>
  R_54.inr_half_ne_zero (h.eq_zero _ (R_54.isNilpotent_of_fst_eq_zero rfl))

/-- `R_54` has infinite weak global dimension: a commutative distributive (here chain) ring that
is not reduced (`T_100456_weakGlobalDim`). -/
theorem R_54_weakGlobalDim_eq : weakGlobalDim R_54 = ⊤ :=
  T_100456_weakGlobalDim R_54 R_54.ideal_distrib R_54.not_isReduced

/-- **`DIM_000005` for `RING_000040`: weak global dimension `∞`**
(`MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top`, `R_54_weakGlobalDim_eq`).  Both global
dimensions are then `∞` as well (`T_100457`). -/
@[dart_ring_fact]
theorem R_40_weakGlobalDim_eq : weakGlobalDim R_40 = ⊤ :=
  MatrixWeakGlobalDim.weakGlobalDim_matrix_eq_top (ι := Fin 2) R_54_weakGlobalDim_eq

/-- `R_54` is uniform: its ideals form a chain. -/
theorem P_105_left_R_54' : P_105.left R_54 :=
  ⟨inferInstance, fun I J hI hJ => by
    rcases R_54.chain I J with h | h
    · rwa [inf_eq_left.mpr h]
    · rwa [inf_eq_right.mpr h]⟩

theorem R_54_udim_eq : udim R_54 R_54 = 1 := T_100032.mp P_105_left_R_54'

/-- **`DIM_000006` (left) for `RING_000040`: uniform dimension `2`**
(`MatrixRows.udim_matrix`, `udim R_54 = 1`). -/
@[dart_ring_fact]
theorem R_40_udim_eq : udim R_40 R_40 = 2 := by
  have hfin : HasFiniteUniformDimension R_54 R_54 :=
    udim_lt_top_iff.mp (by rw [R_54_udim_eq]; exact ENat.one_lt_top)
  change udim (Matrix (Fin 2) (Fin 2) R_54) (Matrix (Fin 2) (Fin 2) R_54) = 2
  rw [MatrixRows.udim_matrix R_54 hfin 2, R_54_udim_eq]
  rfl

/-- **`DIM_000006` (right) for `RING_000040`: uniform dimension `2`**: `R_54` is commutative, so
transposition is an isomorphism `R_40 ≃+* R_40ᵐᵒᵖ`. -/
@[dart_ring_fact]
theorem R_40_udim_op_eq : udim R_40ᵐᵒᵖ R_40ᵐᵒᵖ = 2 := by
  have := udim_ringEquiv (Matrix.transposeRingEquiv (Fin 2) R_54)
  exact this.symm.trans R_40_udim_eq

end DartLean
