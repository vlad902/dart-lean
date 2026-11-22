module

public import DartLean.Slop.Divisibility.LeftOrePrincipalRight
public import DartLean.RingProperties.P_65.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101099` — right PID ∧ left Ore domain ∧ ¬ right primitive ⟹ left PID

**Citation** (`T_101099/CITE.yaml`): R. A. Beauregard, *Left Ore principal right ideal domains*,
Proc. Amer. Math. Soc. 102 (1988) 459–462, Theorem 14 (a left Ore principal right ideal domain is
a principal left ideal domain or right primitive).

**Proof** (`LeftOrePRI.isPrincipalIdealRing_of_not_P_74_right`).  Not right primitive: for every
atom `p` the simple right module `R / p R` has a nonzero annihilator `U` (a two-sided ideal inside
`p R`).  Then `U ⊆ R p` (`LeftOrePRI.mul_mem_of_right_core`): otherwise `x p ≡ 1 (mod U)` for
some `x`, and the right Noetherian ring `R / U` is Dedekind-finite (shown elementwise with the
ascending chain of right ideals `{q | xⁿ q ∈ U}`), so `p x ≡ 1`, i.e. `1 ∈ p R`.  So every atom is
left bounded, and `LeftOrePRI.isPrincipalIdealRing_of_bounded` (Beauregard's Thm 7 + Cor. 6)
applies.  This replaces Beauregard's route through his Thm 12 (left and right bounds agree,
via Cohn 1987, Prop. 6.2).
-/

variable {R : Type u} [Ring R]

/-- **T_101099** (side codes `3 ∧ 2 ∧ ¬3 ⟹ 2`): *right PID ∧ left Ore domain ∧ not right primitive
⟹ left PID* (Beauregard 1988, Thm 14). -/
@[dart_ring_theorem]
theorem T_101099 : P_65.right R ∧ P_69.left R ∧ ¬ P_74.{u}.right R → P_65.left R := by
  rintro ⟨⟨-, hpir⟩, h69, h74⟩
  have : IsDomain R := h69.1
  exact ⟨h69.1, LeftOrePRI.isPrincipalIdealRing_of_not_P_74_right h69 h74⟩

end DartLean
