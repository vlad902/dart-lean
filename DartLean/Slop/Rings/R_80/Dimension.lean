module

public import DartLean.Slop.Rings.R_80.Corner
public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.ChainConditions.OrthogonalIdempotentsNotNoetherian
public import DartLean.Slop.ChainConditions.CompositionLength
public import DartLean.Slop.Dimension.ClassicalKrullPeirce
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

universe u

theorem R_80_not_isNoetherianRing_left (prm : R_80.Param.{u}) : ¬ IsNoetherianRing (R_80 prm) :=
  not_isNoetherianRing_of_orthogonalIdempotents
    (R_80.eDiag_orthogonalIdempotents prm) (R_80.eDiag_ne_zero prm)

theorem R_80_not_isNoetherianRing_right (prm : R_80.Param.{u}) :
    ¬ IsNoetherianRing (R_80 prm)ᵐᵒᵖ :=
  not_isNoetherianRing_op_of_orthogonalIdempotents
    (R_80.eDiag_orthogonalIdempotents prm) (R_80.eDiag_ne_zero prm)

@[dart_ring_fact]
theorem R_80_length_eq (prm : R_80.Param.{u}) :
    Module.length (R_80 prm) (R_80 prm) = ⊤ :=
  length_self_eq_top_of_not_isNoetherianRing (R_80_not_isNoetherianRing_left prm)

@[dart_ring_fact]
theorem R_80_length_op_eq (prm : R_80.Param.{u}) :
    Module.length (R_80 prm)ᵐᵒᵖ (R_80 prm)ᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_isNoetherianRing (R_80_not_isNoetherianRing_right prm)

/-! ## `DIM_000003` (cardinality): `#R_80 = #F ^ ℵ₀` -/

namespace R_80

open R_80

variable (prm : R_80.Param.{u})

/-- On `B`, an operator is determined by its values on the basis vectors `eⱼ ∈ X` and `eⱼ ∈ Y`:
the `X`-part of the action is an honest finite matrix sum by row-finiteness / finiteness of the
`N` block. -/
theorem eq_of_basis {f g : E_80 prm} (hf : f ∈ sub prm) (hg : g ∈ sub prm)
    (hX : ∀ j, f (Pi.single j 1, 0) = g (Pi.single j 1, 0))
    (hY : ∀ j, f (0, Finsupp.single j 1) = g (0, Finsupp.single j 1)) : f = g := by
  classical
  have hUe : ∀ i j, entryU prm f i j = entryU prm g i j := fun i j => by
    simp only [entryU, hX]
  have hNe : ∀ i j, entryN prm f i j = entryN prm g i j := fun i j => by
    simp only [entryN, hX]
  -- the `X`-part
  have hx : ∀ u : X_80 prm, f (u, 0) = g (u, 0) := fun u => by
    refine Prod.ext (funext fun i => ?_) (Finsupp.ext fun i => ?_)
    · obtain ⟨Sf, hSf⟩ := hf.1 i
      obtain ⟨Sg, hSg⟩ := hg.1 i
      have hSf' : ∀ v : X_80 prm, (∀ j ∈ Sf ∪ Sg, v j = 0) → (f (v, 0)).1 i = 0 :=
        fun v hv => hSf v fun j hj => hv j (Finset.mem_union_left _ hj)
      have hSg' : ∀ v : X_80 prm, (∀ j ∈ Sf ∪ Sg, v j = 0) → (g (v, 0)).1 i = 0 :=
        fun v hv => hSg v fun j hj => hv j (Finset.mem_union_right _ hj)
      rw [apply_fst_eq_sum_of_rowFinite prm hSf' u, apply_fst_eq_sum_of_rowFinite prm hSg' u]
      simp only [hUe]
    · obtain ⟨Sf, -, hSf, -⟩ := hf.2
      obtain ⟨Sg, -, hSg, -⟩ := hg.2
      have hSf' : ∀ v : X_80 prm, (∀ j ∈ Sf ∪ Sg, v j = 0) → (f (v, 0)).2 = 0 :=
        fun v hv => hSf v fun j hj => hv j (Finset.mem_union_left _ hj)
      have hSg' : ∀ v : X_80 prm, (∀ j ∈ Sf ∪ Sg, v j = 0) → (g (v, 0)).2 = 0 :=
        fun v hv => hSg v fun j hj => hv j (Finset.mem_union_right _ hj)
      rw [apply_snd_eq_sum_of_finEntries prm hSf' u, apply_snd_eq_sum_of_finEntries prm hSg' u]
      simp only [hNe]
  -- the `Y`-part, `Y` being free on the `eⱼ`
  have hy : ∀ y : Y_80 prm, f (0, y) = g (0, y) := fun y => by
    induction y using Finsupp.induction_linear with
    | zero => exact (map_zero f).trans (map_zero g).symm
    | add a b ha hb =>
      have e : ((0 : X_80 prm), a + b) = ((0 : X_80 prm), a) + (0, b) := by simp
      rw [e, map_add, map_add, ha, hb]
    | single j c =>
      have e : ((0 : X_80 prm), Finsupp.single j c) = c • ((0 : X_80 prm), Finsupp.single j 1) :=
        Prod.ext (by simp) (by simp [Finsupp.smul_single])
      rw [e, map_smul, map_smul, hY]
  refine LinearMap.ext fun z => ?_
  obtain ⟨x, y⟩ := z
  rw [apply_add_split prm f x y, apply_add_split prm g x y, hx, hy]

/-- The `M`-block element with first column `v` and all other blocks zero. -/
noncomputable def colM (v : X_80 prm) : E_80 prm :=
  (LinearMap.inl (F_80 prm) (X_80 prm) (Y_80 prm)).comp
    (((Finsupp.lapply 0 : Y_80 prm →ₗ[F_80 prm] F_80 prm).smulRight v).comp
      (LinearMap.snd (F_80 prm) (X_80 prm) (Y_80 prm)))

theorem colM_mem (v : X_80 prm) : colM prm v ∈ sub prm :=
  ⟨fun _ => ⟨∅, fun u _ => by simp [colM]⟩, ⟨∅, ∅, fun u _ => by simp [colM], fun u i _ => by
    simp [colM]⟩⟩

theorem colM_injective : Function.Injective (fun v : X_80 prm => (⟨colM prm v, colM_mem prm v⟩ :
    ↥(sub prm))) := fun v w h => by
  have := congrArg (fun f : ↥(sub prm) => ((f : E_80 prm) (0, Finsupp.single 0 1)).1) h
  simpa [colM] using this

end R_80

/-- **`RING_000080` has cardinality `#F ^ ℵ₀`** (`DIM_000003`).  An element of
`B = [[U, M], [N, V]]` is determined by its values on the basis vectors of `X = F^ℕ` and
`Y = F^(ℕ)`, giving `#B ≤ (#X × #Y) ^ ℵ₀ = #F ^ ℵ₀`; conversely the `M` block alone embeds
`F^ℕ` (one arbitrary column). -/
@[dart_ring_fact]
theorem R_80_card_eq (prm : R_80.Param.{u}) :
    Cardinal.mk (R_80 prm) = Cardinal.mk prm.F ^ Cardinal.aleph0 := by
  set κ := Cardinal.mk prm.F ^ Cardinal.aleph0 with hκ
  have hκ0 : Cardinal.aleph0 ≤ κ := Cardinal.aleph0_lt_continuum.le.trans (by
    rw [← Cardinal.two_power_aleph0]
    exact Cardinal.power_le_power_right (Cardinal.two_le_iff.mpr ⟨0, 1, zero_ne_one⟩))
  have hFκ : Cardinal.mk prm.F ≤ κ := Cardinal.self_le_power _ Cardinal.one_le_aleph0
  have hX : Cardinal.mk (X_80 prm) = κ := CardFam.mk_nat_arrow _
  have hY : Cardinal.mk (Y_80 prm) ≤ κ := by
    rw [CardFam.mk_finsupp_countable]; exact max_le hκ0 hFκ
  have hZ : Cardinal.mk (Z_80 prm) ≤ κ := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, hX]
    exact Cardinal.mul_le_of_le hκ0 le_rfl hY
  change Cardinal.mk ↥(R_80.sub prm) = κ
  refine le_antisymm ?_ ?_
  · have hinj : Function.Injective (fun f : ↥(R_80.sub prm) =>
        ((fun j => (f : E_80 prm) (Pi.single j 1, 0)),
          (fun j => (f : E_80 prm) (0, Finsupp.single j 1)))) := fun f g h => by
      simp only [Prod.mk.injEq] at h
      exact Subtype.ext (R_80.eq_of_basis prm f.property g.property (congrFun h.1) (congrFun h.2))
    refine (Cardinal.mk_le_of_injective hinj).trans ?_
    rw [Cardinal.mk_prod]
    simp only [Cardinal.lift_id]
    rw [CardFam.mk_nat_arrow]
    have : Cardinal.mk (Z_80 prm) ^ Cardinal.aleph0 ≤ κ := by
      refine (Cardinal.power_le_power_right hZ).trans ?_
      rw [hκ, ← Cardinal.power_mul, Cardinal.aleph0_mul_aleph0]
    exact Cardinal.mul_le_of_le hκ0 this this
  · rw [← hX]
    exact Cardinal.mk_le_of_injective (R_80.colM_injective prm)

/-- **DART's `DIM_000001` (classical Krull dimension) for `RING_000080`: `1`.**  With the projection
`eX` onto `X`, the Peirce corners are `(1 − eX) B (1 − eX) ≅ End_F(Y)` and `eX B eX ≅ End_F(Y)ᵒᵖ`
(`R_80.cornerYEquiv`, `R_80.cornerXEquiv`), and `End_F(Y)` (`dim Y = ℵ₀`) has dimension `1`
(`ringClassicalKrullDim_moduleEnd`).  Every prime of `B` misses `eX` or `1 − eX`, so
`dim B ≤ max (dim eXBeX) (dim (1−eX)B(1−eX)) = 1`
(`CornerKrull.ringClassicalKrullDim_le_max_corner`); conversely a corner's dimension is a lower
bound (`CornerKrull.ringClassicalKrullDim_corner_le`). -/
@[dart_ring_fact]
theorem R_80_krullDim_eq (prm : R_80.Param.{u}) :
    ringClassicalKrullDim (R_80 prm) = 1 := by
  have hY : ringClassicalKrullDim ((R_80.eX_idem prm).one_sub).Corner = 1 := by
    rw [← ringClassicalKrullDim_eq_of_ringEquiv (R := Module.End (F_80 prm) (Y_80 prm))
      (R_80.cornerYEquiv prm)]
    exact ringClassicalKrullDim_moduleEnd (by rw [rank_finsupp_self]; simp)
  have hX : ringClassicalKrullDim (R_80.eX_idem prm).Corner = 1 := by
    rw [ringClassicalKrullDim_eq_of_ringEquiv (R_80.cornerXEquiv prm), ringClassicalKrullDim_op, hY]
  refine le_antisymm ?_ ?_
  · refine (CornerKrull.ringClassicalKrullDim_le_max_corner (R_80.eX_idem prm)).trans ?_
    rw [hX, hY, max_self]
  · rw [← hY]
    exact CornerKrull.ringClassicalKrullDim_corner_le _

end DartLean
