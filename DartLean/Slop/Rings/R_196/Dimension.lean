module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_196.Def
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_165.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

open Cardinal

namespace DartLean

open FreeField R196

namespace R_196

variable (prm : R_196.Param.{u})

/-- `W = V ⊔ V` is countable: a universal localization of the countable algebra `A8`. -/
theorem mk_W_le : #W ≤ ℵ₀ := by
  refine (CardFam.mk_univLoc_le _).trans (max_le le_rfl ?_)
  refine (FreeAlgebra.cardinalMk_le_max_lift _ _).trans ?_
  simp

/-- `D` is infinite: `ℚ → A8 → W → D` is a ring map from a field. -/
theorem infinite_D : Infinite prm.D :=
  Infinite.of_injective _ ((φ prm).comp (algebraMap ℚ A8)).injective

end R_196

/-- **`RING_000196` has cardinality `#D`** (`DIM_000003`).  As a set `R_196 = A8 × D/W` with `A8`
and `W` countable, so `#R_196 = ℵ₀ · #(D/W)`, and `#D = #(D/W) · #W` lies between `#(D/W)` and
`ℵ₀ · #(D/W)`; as `D` is infinite, both equal `#D`. -/
@[dart_ring_fact]
theorem R_196_card_eq (prm : R_196.Param.{u}) : Cardinal.mk (R_196 prm) = #prm.D := by
  have hD := R_196.infinite_D prm
  have hA : #A8 = ℵ₀ := by
    rw [FreeAlgebra.cardinalMk_eq_max_lift]; simp
  have hWs : #(R_196.Wsub prm) ≤ ℵ₀ := by
    change #(Set.range prm.j) ≤ ℵ₀
    have := mk_range_le_lift (f := ⇑prm.j)
    rw [lift_uzero] at this
    exact this.trans (lift_le_aleph0.mpr R_196.mk_W_le)
  have hDM : #prm.D = #(R_196.M prm) * #(R_196.Wsub prm) := by
    rw [(AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := R_196.Wsub prm)).cardinal_eq,
      mk_prod, lift_id, lift_id]
  change #(A8 × R_196.M prm) = _
  rw [mk_prod, lift_uzero, hA, lift_aleph0]
  refine le_antisymm ?_ ?_
  · exact mul_le_of_le (aleph0_le_mk _) (aleph0_le_mk _) (mk_le_of_surjective R_196.mk_surjective)
  · rw [hDM, mul_comm]
    gcongr


/-! ### Classical Krull dimension -/

namespace R_196

/-- `A8 = ℚ⟨x₀, …, x₇⟩ ↠ ℚ⟨x₀, x₁⟩`, killing the last six generators. -/
noncomputable def toFree2 : A8 →ₐ[ℚ] FreeAlgebra ℚ (Fin 2) :=
  FreeAlgebra.lift ℚ fun i : Fin 8 =>
    if h : i.val < 2 then FreeAlgebra.ι ℚ ⟨i.val, h⟩ else 0

theorem toFree2_surjective : Function.Surjective toFree2 := by
  intro y
  induction y using FreeAlgebra.induction with
  | grade0 r => exact ⟨algebraMap ℚ A8 r, by simp⟩
  | grade1 j =>
    refine ⟨FreeAlgebra.ι ℚ (Fin.castLE (by norm_num) j), ?_⟩
    have hj : j.val < 2 := j.isLt
    simp only [toFree2, FreeAlgebra.lift_ι_apply, Fin.val_castLE, hj, dite_true]
  | mul a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' * b', map_mul _ _ _⟩
  | add a b ha hb =>
    obtain ⟨a', rfl⟩ := ha
    obtain ⟨b', rfl⟩ := hb
    exact ⟨a' + b', map_add _ _ _⟩

end R_196

/-- **DART's `DIM_000001` for `RING_000196`: `∞`.**  The square-zero ideal `0 ⋉ D/W` lies in every
prime, so `dim (A8 ⋉ D/W) = dim A8` (`ringClassicalKrullDim_trivSqZeroExt`), and the free algebra
`A8 = ℚ⟨x₀, …, x₇⟩` maps onto `ℚ⟨x₀, x₁⟩`, which has infinite classical Krull dimension
(`R_165_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_196_krullDim_eq (prm : R_196.Param.{u}) :
    ringClassicalKrullDim (R_196 prm) = ⊤ := by
  change ringClassicalKrullDim (TrivSqZeroExt A8 (R_196.M prm)) = ⊤
  rw [ringClassicalKrullDim_trivSqZeroExt]
  have h := ringClassicalKrullDim_le_of_surjective (R_196.toFree2 : A8 →+* FreeAlgebra ℚ (Fin 2))
    R_196.toFree2_surjective
  have h165 : ringClassicalKrullDim (FreeAlgebra ℚ (Fin 2)) = ⊤ := R_165_krullDim_eq
  rw [h165] at h
  exact top_le_iff.mp h

end DartLean
