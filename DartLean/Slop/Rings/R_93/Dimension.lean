module

public import DartLean.Slop.Rings.R_93.Def
public import DartLean.Slop.Endomorphism.EndFinsuppCard
public import DartLean.Slop.Dimension.ClassicalKrullConstructions
public import DartLean.Slop.Rings.R_93.Subsets
public import DartLean.Slop.Socle.LoewyLeftovers
public import DartLean.Slop.Dimension.ClassicalKrullDimension
public import DartLean.Slop.ChainConditions.CompositionLength

@[expose] public section

namespace DartLean

section

open MatrixUnits

/-- DART's `DIM_000002` (composition length) for `RING_000093`, **left** value: `∞`. -/
@[dart_ring_fact]
theorem R_93_length_eq : Module.length R_93 R_93 = ⊤ :=
  length_self_eq_top_of_not_P_39 not_P_39_R_93

/-- DART's `DIM_000002` (composition length) for `RING_000093`, **right** value: `∞`. -/
@[dart_ring_fact]
theorem R_93_length_op_eq : Module.length R_93ᵐᵒᵖ R_93ᵐᵒᵖ = ⊤ :=
  length_self_eq_top_of_not_P_39 (R := R_93ᵐᵒᵖ) fun h =>
    not_P_39_R_93 ((SymmetricRingProperty.symmetric_iff R_93 P_39).mpr h)

/-- **`#R_93 = 𝔠`** (DART `DIM_000003`): `R_93 ⊆ End_ℚ(ℕ →₀ ℚ)` (of cardinality `𝔠`) contains
the rank-one maps `v ↦ (∑ vⱼ gⱼ) e₀` for every `g : ℕ → ℚ`. -/
@[dart_ring_fact]
theorem R_93_card_eq : Cardinal.mk R_93 = Cardinal.continuum := by
  refine EndFinsupp.mk_eq_continuum_of_rowMap R_93.toEnd R_93.toEnd_injective fun g => ?_
  exact ⟨⟨EndFinsupp.rowMap g,
    R_58S_le_R_93Sub (mem_R_58S.mpr (EndFinsupp.range_rowMap_fg g))⟩, rfl⟩

open R_93 in
/-- **DART's `DIM_000001` for `RING_000093`: `1`.**  `R_93 = ℚ·1 + Soc(End V)` is a "scalar +
finite rank" ring, whose ideals are `0 ⊊ Soc ⊊ R`, all of them prime except `R`
(`ringClassicalKrullDim_scalarFR`). -/
@[dart_ring_fact]
theorem R_93_krullDim_eq : ringClassicalKrullDim R_93 = 1 :=
  ringClassicalKrullDim_scalarFR toEndAlg toEndAlg_injective toEndAlg_rankOne toEndAlg_fr

end

/-- **Loewy length** of `R_93 = ℚ·1 + S` (left): `2`.  The socle `S = ker (R_93 ↠ ℚ)` is a maximal
left ideal (`R_93_mem_socle_iff`) and `R_93` is not semisimple. -/
@[dart_ring_fact]
theorem R_93_loewyLength_eq : loewyLengthLeft R_93 = 2 :=
  loewyLengthLeft_eq_two_of_exists_mul_sub_one (P := fun y => R_93.toQ y = 0)
    (fun x hx => (R_93_mem_socle_iff x).2 hx)
    (fun y hy => ⟨_, (R_93.toQ_algebraMap_inv_mul_sub_one y).resolve_right hy⟩)
    R_93_not_isSemisimpleRing

/-- **Loewy length** of `R_93` (right): `2`. -/
@[dart_ring_fact]
theorem R_93_loewyLength_op_eq : loewyLengthLeft R_93ᵐᵒᵖ = 2 :=
  loewyLengthRight_eq_two_of_exists_mul_sub_one (P := fun y => R_93.toQ y = 0)
    (fun x hx => (R_93_mem_socle_op_iff (MulOpposite.op x)).2 hx)
    (fun y hy => ⟨algebraMap ℚ R_93 (R_93.toQ y)⁻¹, by
      rw [map_sub, map_mul, AlgHom.commutes, map_one]
      exact sub_eq_zero.mpr (mul_inv_cancel₀ hy)⟩)
    R_93_not_isSemisimpleRing

end DartLean
