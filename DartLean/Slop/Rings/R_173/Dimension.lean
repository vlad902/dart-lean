module

public import DartLean.Slop.Framework.CardinalityTools
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_173.Subsets
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullDimension

@[expose] public section

namespace DartLean

/-- **`#R_173 = ℵ₀`** (DART `DIM_000003`): countable (`P_149_R_173`) and not finite. -/
@[dart_ring_fact]
theorem R_173_card_eq : Cardinal.mk R_173 = Cardinal.aleph0 := by
  have : Countable R_173 := P_149_R_173
  exact mk_eq_aleph0_of_not_finite not_P_43_R_173

open R_173 in
/-- **DART's `DIM_000001` for `RING_000173`: `1`.**  `R_173 = ℚ·1 + FM_ω(ℚ)` is a "scalar +
finite rank" ring, whose ideals are `0 ⊊ FM ⊊ R`, all of them prime except `R`
(`ringClassicalKrullDim_scalarFR`). -/
@[dart_ring_fact]
theorem R_173_krullDim_eq : ringClassicalKrullDim R_173 = 1 :=
  ringClassicalKrullDim_scalarFR toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

/-- **Loewy length** of `R_173 = ℚ·1 + FM_ω(ℚ)` (left): `2`.  The socle `FM_ω(ℚ)`
(`R_173_mem_socle_iff`) has quotient `ℚ`. -/
@[dart_ring_fact]
theorem R_173_loewyLength_eq : loewyLengthLeft R_173 = 2 := by
  refine loewyLengthLeft_eq_two_of_exists_mul_sub_one (P := fun y => R_173.toEnd y ∈ R_173FM)
    (fun x hx => (R_173_mem_socle_iff x).2 hx) (fun y hy => ?_) not_P_5_R_173
  obtain ⟨q, hq0, hq⟩ := R_173.exists_scalar_inv hy
  refine ⟨algebraMap ℚ R_173 q⁻¹, ?_⟩
  have : R_173.toEnd (algebraMap ℚ R_173 q⁻¹ * y - 1) =
      q⁻¹ • (R_173.toEnd y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) := by
    rw [map_sub, map_mul, map_one, R_173.toEnd_algebraMap, smul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one q, smul_mul_assoc, one_mul,
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
  change R_173.toEnd _ ∈ R_173FM
  rw [this]
  exact R_173FM_smul_mem _ hq

/-- **Loewy length** of `R_173` (right): `2`. -/
@[dart_ring_fact]
theorem R_173_loewyLength_op_eq : loewyLengthLeft R_173ᵐᵒᵖ = 2 := by
  rw [← loewyLengthRight_eq_loewyLengthLeft_op]
  refine loewyLengthRight_eq_two_of_exists_mul_sub_one (P := fun y => R_173.toEnd y ∈ R_173FM)
    (fun x hx => (R_173_mem_socle_op_iff (MulOpposite.op x)).2 hx) (fun y hy => ?_) not_P_5_R_173
  obtain ⟨q, hq0, hq⟩ := R_173.exists_scalar_inv hy
  refine ⟨algebraMap ℚ R_173 q⁻¹, ?_⟩
  have : R_173.toEnd (y * algebraMap ℚ R_173 q⁻¹ - 1) =
      q⁻¹ • (R_173.toEnd y - algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ)) q) := by
    rw [map_sub, map_mul, map_one, R_173.toEnd_algebraMap, smul_sub,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one q, mul_smul_comm, mul_one,
      smul_smul, inv_mul_cancel₀ hq0, one_smul]
  change R_173.toEnd _ ∈ R_173FM
  rw [this]
  exact R_173FM_smul_mem _ hq

end DartLean
