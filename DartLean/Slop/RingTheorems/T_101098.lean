module

public import DartLean.Slop.Divisibility.LeftOrePrincipalRight
public import DartLean.RingProperties.P_65.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101098` — right PID ∧ left Ore domain ∧ ¬ left primitive ⟹ left PID

**Citation** (`T_101098/CITE.yaml`): R. A. Beauregard, *Left Ore principal right ideal domains*,
Proc. Amer. Math. Soc. 102 (1988) 459–462, Theorem 8 (a left Ore principal right ideal domain is
a principal left ideal domain or left primitive).

**Proof** (`LeftOrePRI.isPrincipalIdealRing_of_not_P_74_left`).  Not left primitive makes every
atom `p` (`p R` a maximal right ideal; `R p` is then a maximal left ideal) left bounded: the core
of `R p` is nonzero.  `LeftOrePRI.isPrincipalIdealRing_of_bounded` (Beauregard's Thm 7 + Cor. 6)
then gives that every left ideal is principal.  Our proof of Thm 7 is self-contained: it replaces
the factorization theory the paper cites (Beauregard 1974, Cohn 1987: lengths, similarity, bounds
of atoms) by an elementwise duality between principal left ideals over `R a` and right ideals over
`a R`, and "an injective endomorphism of an Artinian module is surjective"; see the module
docstring of `DartLean/Slop/Divisibility/LeftOrePrincipalRight.lean`.
-/

variable {R : Type u} [Ring R]

/-- **T_101098** (side codes `3 ∧ 2 ∧ ¬2 ⟹ 2`): *right PID ∧ left Ore domain ∧ not left primitive
⟹ left PID* (Beauregard 1988, Thm 8). -/
@[dart_ring_theorem]
theorem T_101098 : P_65.right R ∧ P_69.left R ∧ ¬ P_74.{u}.left R → P_65.left R := by
  rintro ⟨⟨-, hpir⟩, h69, h74⟩
  have : IsDomain R := h69.1
  exact ⟨h69.1, LeftOrePRI.isPrincipalIdealRing_of_not_P_74_left h69 h74⟩

end DartLean
