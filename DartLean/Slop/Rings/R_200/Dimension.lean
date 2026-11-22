module

public import DartLean.Slop.Framework.CardinalityFamilies
public import DartLean.Slop.Rings.R_200.Def
public import Mathlib.Data.Finsupp.Encodable

@[expose] public section

open Cardinal

namespace DartLean

namespace R_200

/-- `#G = ℵ₀`: `G ≅ ℕ →₀ ℚ`. -/
theorem mk_Γ : #Γ = ℵ₀ := by
  rw [expsEquiv.toEquiv.cardinal_eq]
  have : Infinite (ℕ →₀ ℚ) := Infinite.of_injective (fun q : ℚ => Finsupp.single 0 q)
    (Finsupp.single_injective 0)
  exact mk_eq_aleph0 _

/-- The positive element `p₁⁻¹` of `G`. -/
noncomputable abbrev gInv : Γ := -gen 0

theorem gInv_pos : 0 < gInv := neg_pos.mpr (gen_neg 0)

/-- `k ↦ p₁⁻ᵏ`, an order embedding `ℕ ↪o G`. -/
noncomputable def powEmb : ℕ ↪o Γ :=
  OrderEmbedding.ofStrictMono (fun k : ℕ => k • gInv) fun _ _ h => nsmul_lt_nsmul_left gInv_pos h

theorem powEmb_mem (k : ℕ) : powEmb k ∈ G 1 1 :=
  AddSubgroup.nsmul_mem _ (AddSubgroup.neg_mem _ (gen_mem_G (by norm_num))) k

end R_200

/-- **`RING_000200` has cardinality `#K ^ ℵ₀`** (`DIM_000003`).  An element of `A` is a Hahn series
on the countable group `G`, so `#A ≤ #K ^ ℵ₀`; conversely the series supported on
`{p₁⁻ᵏ : k ∈ ℕ} ⊆ G_{1,1}`, a well-ordered set, are an arbitrary `ℕ`-indexed family of
coefficients. -/
@[dart_ring_fact]
theorem R_200_card_eq (prm : R_200.Param.{u}) : Cardinal.mk (R_200 prm) = #prm.F ^ ℵ₀ := by
  change #(R_200.MLA prm.F) = _
  refine le_antisymm ?_ ?_
  · refine (mk_subtype_le _).trans ((mk_le_of_injective HahnSeries.coeff_injective).trans ?_)
    rw [mk_arrow, R_200.mk_Γ, lift_aleph0, lift_uzero]
  · rw [← CardFam.mk_powerSeries]
    have hmem : ∀ f : PowerSeries prm.F,
        HahnSeries.embDomain R_200.powEmb (HahnSeries.toPowerSeries.symm f) ∈ R_200.Asub prm.F :=
      fun f => R_200.mem_Asub_of one_ne_zero fun g hg => by
        obtain ⟨k, -, rfl⟩ := HahnSeries.support_embDomain_subset hg
        exact R_200.powEmb_mem k
    refine mk_le_of_injective (f := fun f : PowerSeries prm.F =>
      (⟨_, hmem f⟩ : R_200.MLA prm.F)) fun f g h => ?_
    have := congrArg Subtype.val h
    exact HahnSeries.toPowerSeries.symm.injective (HahnSeries.embDomain_injective this)

end DartLean
