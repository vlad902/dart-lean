module

public import DartLean.Slop.RingTheorems.T_101098
public import DartLean.Slop.RingTheorems.T_67
public import DartLean.Slop.RingTheorems.T_562
public import DartLean.Slop.RingProperties.P_176.SemiNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101100` — right PID ∧ left Ore domain ⟹ left semi-Noetherian

**Citation** (`T_101100/CITE.yaml`): R. A. Beauregard, *Left Ore principal right ideal domains*,
Proc. Amer. Math. Soc. 102 (1988) 459–462, Theorem 8 / Corollary 9 (such a ring is a principal
left ideal domain or has zero Jacobson radical); the step to semi-Noetherian is immediate.

**Proof.**  If `R` is left primitive, then `J(R) = 0` (`T_67`) and every nonzero left ideal `I`
has a maximal submodule (`P_176_of_jacobson_eq_bot`: `Rad I ⊆ J(R) = 0`).  Otherwise `R` is a
principal left ideal domain by `T_101098`, hence left Noetherian, hence left semi-Noetherian
(`T_562`).
-/

variable {R : Type u} [Ring R]

/-- **T_101100** (side codes `3 ∧ 2 ⟹ 2`): *right PID ∧ left Ore domain ⟹ left semi-Noetherian*
(Beauregard 1988, Thm 8 / Cor. 9). -/
@[dart_ring_theorem]
theorem T_101100 : P_65.right R ∧ P_69.left R → P_176.{u}.left R := by
  rintro ⟨h65, h69⟩
  by_cases h74 : P_74.{u}.left R
  · exact P_176_of_jacobson_eq_bot (T_67 (Or.inl h74))
  · obtain ⟨-, hpir⟩ := T_101098 ⟨fun h => h74 h.1, h65, h69⟩
    exact T_562 (show IsNoetherianRing R from inferInstance)

end DartLean
