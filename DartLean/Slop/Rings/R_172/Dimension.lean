module

public import DartLean.Slop.Rings.R_171.Dimension
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.Rings.R_172.P_163

@[expose] public section

open Cardinal

namespace DartLean

namespace R_172

variable (prm : R_171.Param.{u})

/-- The carrier of `R_172`, unfolded so that its elements are linear maps. -/
abbrev EndT : Type u := Module.End (R_171 prm)ᵐᵒᵖ (M prm × R_171 prm)

/-- Left multiplication by `s`, a right `S`-module endomorphism of `S`. -/
noncomputable def mulLeftOp (s : R_171 prm) : R_171 prm →ₗ[(R_171 prm)ᵐᵒᵖ] R_171 prm where
  toFun t := s * t
  map_add' a b := mul_add s a b
  map_smul' r t := by simp [MulOpposite.smul_eq_mul_unop, mul_assoc]

/-- `S ↪ End(M ⊕ S)`, `s ↦ (m, t) ↦ (0, s t)`. -/
noncomputable def embS (s : R_171 prm) : EndT prm :=
  (LinearMap.inr _ _ _).comp ((mulLeftOp prm s).comp (LinearMap.snd _ _ _))

theorem embS_injective : Function.Injective (embS prm) := fun s t h => by
  have := congrArg (fun φ : EndT prm => (φ (0, 1)).2) h
  simpa [embS, mulLeftOp] using this

/-- An endomorphism of `M ⊕ S` is determined by its values on the generators `(e, 0)`, `(0, 1)`. -/
theorem eval_injective :
    Function.Injective (fun φ : EndT prm => (φ (DartLean.R_172.P163.eM prm, 0), φ (0, 1))) := by
  intro φ ψ h
  simp only [Prod.mk.injEq] at h
  refine LinearMap.ext fun x => ?_
  obtain ⟨m, t⟩ := x
  obtain ⟨s, hs⟩ := (mem_M prm).mp m.property
  have hx : ((m, t) : M prm × R_171 prm) =
      MulOpposite.op (m : R_171 prm) • (DartLean.R_172.P163.eM prm, 0) + MulOpposite.op t • (0, 1) := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Submodule.coe_smul, DartLean.R_172.P163.eM,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
      rw [hs, ← mul_assoc, R_171.e_mul_e]
    · simp [MulOpposite.smul_eq_mul_unop]
  rw [hx, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h.1, h.2]

end R_172

/-- **`RING_000172` has cardinality `max ℵ₀ #k`** (`DIM_000003`).  `R_172 = End(M ⊕ S)` with
`S = R_171`: an endomorphism is determined by the images of the two generators `(e, 0)`, `(0, 1)`,
so `#R_172 ≤ #S`, and left multiplications embed `S`; hence `#R_172 = #R_171 = max ℵ₀ #k`. -/
@[dart_ring_fact]
theorem R_172_card_eq (prm : R_172.Param.{u}) : Cardinal.mk (R_172 prm) = max ℵ₀ (#prm.k) := by
  rw [← R_171_card_eq prm]
  change #(R_172.EndT prm) = _
  refine le_antisymm ?_ (mk_le_of_injective (R_172.embS_injective prm))
  refine (mk_le_of_injective (R_172.eval_injective prm)).trans ?_
  have hS : ℵ₀ ≤ #(R_171 prm) := by rw [R_171_card_eq]; exact le_max_left _ _
  have hP : #(R_172.M prm × R_171 prm) ≤ #(R_171 prm) := by
    rw [mk_prod, lift_id, lift_id]
    exact mul_le_of_le hS (mk_subtype_le _) le_rfl
  rw [mk_prod]
  simp only [lift_id]
  exact mul_le_of_le hS hP hP

/-- **DART's `DIM_000001` for `RING_000172`: `∞`.**  `R_171` is a (full) corner of `R_172`
(`RR_24.fullCornerOf`), a corner's classical Krull dimension is at most the ring's
(`ringClassicalKrullDim_le_of_fullCornerOf`), and `R_171` has dimension `∞`
(`R_171_krullDim_eq`). -/
@[dart_ring_fact]
theorem R_172_krullDim_eq (prm : R_172.Param.{u}) :
    ringClassicalKrullDim (R_172 prm) = ⊤ :=
  top_le_iff.mp ((R_171_krullDim_eq prm).symm.le.trans
    (ringClassicalKrullDim_le_of_fullCornerOf (RR_24.fullCornerOf prm)))

@[dart_ring_fact]
theorem R_172_krullDim_op_eq (prm : R_172.Param.{u}) :
    ringClassicalKrullDim (R_172 prm)ᵐᵒᵖ = ⊤ := by
  rw [ringClassicalKrullDim_op]; exact R_172_krullDim_eq prm

end DartLean
