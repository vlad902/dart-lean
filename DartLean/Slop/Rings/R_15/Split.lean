module

public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.Finsupp.SumProd
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.SimpleModule.Basic

@[expose] public section

namespace DartLean

namespace R_15.Split

/-! # The splitting `V ≅ V ⊕ V` of the countable-dimensional space

`V = ℕ →₀ ℚ` splits as `V × V` along a bijection `ℕ ≃ ℕ ⊕ ℕ`.  The four endomorphisms
`ι₁, ι₂, π₁, π₂` of `V` recording that splitting satisfy

```
π₁ ι₁ = 1,  π₁ ι₂ = 0,  π₂ ι₁ = 0,  π₂ ι₂ = 1,  ι₁ π₁ + ι₂ π₂ = 1,
```

which is the standard witness that `End_ℚ(V)` fails to be Dedekind finite and fails IBN.  Because
these are ring-theoretic identities they survive any ring homomorphism, in particular the quotient
`T ↠ T/S = R_58` — which is why they live in their own file rather than inside `R_15/P_44.lean`
(where an unexported copy of the same data is used).

Also recorded here: `ι₂` is injective with non-finitely-generated range, which is what keeps
`ι₂ π₂` outside the finite-rank ideal `S`, i.e. what makes the failure survive the quotient. -/

abbrev V := ℕ →₀ ℚ

/-- `V ≅ V × V`, from `ℕ ≃ ℕ ⊕ ℕ`. -/
noncomputable def splitEquiv : V ≃ₗ[ℚ] V × V :=
  (Finsupp.domLCongr Equiv.natSumNatEquivNat.symm).trans (Finsupp.sumFinsuppLEquivProdFinsupp ℚ)

noncomputable def ι₁ : Module.End ℚ V := splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inl ℚ V V
noncomputable def ι₂ : Module.End ℚ V := splitEquiv.symm.toLinearMap ∘ₗ LinearMap.inr ℚ V V
noncomputable def π₁ : Module.End ℚ V := LinearMap.fst ℚ V V ∘ₗ splitEquiv.toLinearMap
noncomputable def π₂ : Module.End ℚ V := LinearMap.snd ℚ V V ∘ₗ splitEquiv.toLinearMap

theorem π₁_comp_ι₁ : π₁ ∘ₗ ι₁ = LinearMap.id := by
  simp [π₁, ι₁, LinearMap.comp_assoc, LinearMap.fst_comp_inl]

theorem π₂_comp_ι₂ : π₂ ∘ₗ ι₂ = LinearMap.id := by
  simp [π₂, ι₂, LinearMap.comp_assoc, LinearMap.snd_comp_inr]

theorem π₂_comp_ι₁ : π₂ ∘ₗ ι₁ = 0 := by
  simp [π₂, ι₁, LinearMap.comp_assoc, LinearMap.snd_comp_inl]

theorem π₁_comp_ι₂ : π₁ ∘ₗ ι₂ = 0 := by
  simp [π₁, ι₂, LinearMap.comp_assoc, LinearMap.fst_comp_inr]

private theorem inl_fst_add_inr_snd (p : V × V) :
    LinearMap.inl ℚ V V (LinearMap.fst ℚ V V p) + LinearMap.inr ℚ V V (LinearMap.snd ℚ V V p) =
      p := by
  simp

theorem ι₁_comp_π₁_add_ι₂_comp_π₂ : ι₁ ∘ₗ π₁ + ι₂ ∘ₗ π₂ = LinearMap.id := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, LinearMap.coe_comp, Function.comp_apply, ι₁, ι₂, π₁, π₂,
    LinearEquiv.coe_toLinearMap, LinearMap.id_apply]
  rw [← map_add, inl_fst_add_inr_snd, splitEquiv.symm_apply_apply]

/-! The same five identities, spelled with the ring operations of `Module.End ℚ V` — the form that
transports along a ring homomorphism. -/

theorem π₁_mul_ι₁ : π₁ * ι₁ = 1 := π₁_comp_ι₁
theorem π₂_mul_ι₂ : π₂ * ι₂ = 1 := π₂_comp_ι₂
theorem π₂_mul_ι₁ : π₂ * ι₁ = 0 := π₂_comp_ι₁
theorem π₁_mul_ι₂ : π₁ * ι₂ = 0 := π₁_comp_ι₂
theorem ι₁_mul_π₁_add_ι₂_mul_π₂ : ι₁ * π₁ + ι₂ * π₂ = 1 := ι₁_comp_π₁_add_ι₂_comp_π₂

theorem ι₂_injective : Function.Injective ι₂ :=
  splitEquiv.symm.injective.comp fun _ _ h => (Prod.mk_inj.mp h).2

/-- The range of `ι₂` is a copy of `V` inside `V`, hence not finitely generated. -/
theorem range_ι₂_not_fg : ¬ (LinearMap.range ι₂).FG := by
  intro hfg
  have hfin : Module.Finite ℚ (LinearMap.range ι₂) := Module.Finite.iff_fg.mpr hfg
  have hV : Module.Finite ℚ V :=
    Module.Finite.equiv (LinearEquiv.ofInjective ι₂ ι₂_injective).symm
  have hrank : Module.rank ℚ V < Cardinal.aleph0 := Module.rank_lt_aleph0 ℚ V
  simp at hrank

/-- `ι₂ π₂` has infinite rank: its range contains the range of `ι₂ = (ι₂ π₂) ι₂`. -/
theorem range_ι₂_comp_π₂_not_fg : ¬ (LinearMap.range (ι₂ ∘ₗ π₂)).FG := by
  intro hfg
  have hcalc : (ι₂ ∘ₗ π₂) ∘ₗ ι₂ = ι₂ := by
    change (ι₂ * π₂) * ι₂ = ι₂
    rw [mul_assoc, π₂_mul_ι₂, mul_one]
  have hle : LinearMap.range ι₂ ≤ LinearMap.range (ι₂ ∘ₗ π₂) := by
    conv_lhs => rw [← hcalc]
    exact LinearMap.range_comp_le_range ι₂ (ι₂ ∘ₗ π₂)
  exact range_ι₂_not_fg (hfg.of_le hle)

end R_15.Split

end DartLean
