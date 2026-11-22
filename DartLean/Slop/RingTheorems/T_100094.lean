module

public import DartLean.RingProperties.P_162.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100094` — an anti-automorphic ring is left–right symmetric

**Citation** (`T_100094/CITE.yaml`): T. Y. Lam, *Exercises in Classical Ring Theory*, 2nd ed.,
comment to Ex. 6.10, p. 87: a ring isomorphic to its opposite is left Noetherian (resp. Artinian)
iff it is right Noetherian (resp. Artinian).

**Strengthening.**  The source states it for the two chain conditions; the argument is transport
along `R ≃+* Rᵐᵒᵖ`, so it holds for every `RingProperty`, and as an equivalence.  Since
`P.right R` is *defined* as `P.toPred Rᵐᵒᵖ`, this is `P.well_defined` applied to the
anti-automorphism.

The closure computation uses this for every property directly, keyed on `P_162` in place of
commutativity (`DartLean.Closure.Tables.rule_anti`). The per-property `LOG*.yaml` rows are kept
only for tools that model DaRT's own engine, whose built-in left/right transfer rules
(`standardfacts.tmpl`) are keyed on commutativity, `ring_deduced("has",0,1)`. Once those are keyed
on `ring_deduced("has",0,162)` instead, the rows add nothing and this entry can be deleted. -/

variable {R : Type u} [Ring R]

/-- **T_100094**: in an anti-automorphic ring (`R ≃+* Rᵐᵒᵖ`, `PROP_000162`) every one-sided property
holds on the left iff it holds on the right. -/
theorem T_100094 (P : RingProperty) (h : P_162 R) : P.left R ↔ P.right R := by
  obtain ⟨ψ⟩ := h
  exact ⟨P.well_defined ψ, P.well_defined ψ.symm⟩

end DartLean
