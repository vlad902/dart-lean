module

public import DartLean.Slop.Injectivity.EndSelfInjective
public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Rings.R_15.Split

@[expose] public section

namespace DartLean

/-! # `RING_000015` is right self-injective

`R_15 = End_ℚ(ℚ^{(ℕ)})` satisfies `Module.Injective R_15ᵐᵒᵖ R_15ᵐᵒᵖ`, i.e. `PROP_000080`
"on the right", by Baer's criterion in `R_15ᵐᵒᵖ` (`DartLean/Slop/Injectivity/EndSelfInjective.lean`); the only
input beyond the general argument is the splitting `V ≅ V ⊕ V` of `DartLean.R_15.Split`.

`R_15` is **not** left self-injective — see `DartLean/Slop/Rings/R_15/P_80.lean`. -/

/-- `V = ℚ^{(ℕ)}` splits as `V ⊕ V`, in the four-element ring-theoretic form that
`EndSelfInjective` wants. -/
theorem R_15_split : ∃ ι₁ ι₂ π₁ π₂ : Module.End ℚ (ℕ →₀ ℚ),
    π₁ * ι₁ = 1 ∧ π₂ * ι₂ = 1 ∧ π₁ * ι₂ = 0 ∧ π₂ * ι₁ = 0 :=
  ⟨R_15.Split.ι₁, R_15.Split.ι₂, R_15.Split.π₁, R_15.Split.π₂, R_15.Split.π₁_mul_ι₁, R_15.Split.π₂_mul_ι₂,
    R_15.Split.π₁_mul_ι₂, R_15.Split.π₂_mul_ι₁⟩

/-- **`RING_000015` is right self-injective**: `PROP_000080` "on the right". -/
theorem R_15_module_injective_op : Module.Injective R_15ᵐᵒᵖ R_15ᵐᵒᵖ :=
  EndSelfInjective.module_injective_op_moduleEnd (K := ℚ) (V := ℕ →₀ ℚ) R_15_split

end DartLean
