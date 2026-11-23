module

public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.Rings.R_15.Def
public import DartLean.Slop.Rings.R_15.SelfInjective

@[expose] public section

namespace DartLean

/- `P_80 R := Module.Injective R R` uses the default `Module R R` instance (`Semiring.toModule`,
`r • x = r * x`), whose submodules are the LEFT ideals of `R` — so this is "left self-injective".
DART records `has_on_left = false` for `R_15` (RING_000015), i.e. `Module.End ℚ (ℕ →₀ ℚ)` is *not*
left self-injective, while the right-handed statement `P_80.right R = Module.Injective Rᵐᵒᵖ Rᵐᵒᵖ`
holds. -/

/-- **`PROP_000080` ("self-injective") holds for `RING_000015` on the right.**  Proved by Baer's
criterion in `R_15ᵐᵒᵖ`, `R_15_module_injective_op`
(`DartLean/Slop/Rings/R_15/SelfInjective.lean`). -/
@[dart_ring_property]
theorem P_80_right_R_15 : P_80.right R_15 := R_15_module_injective_op

end DartLean
