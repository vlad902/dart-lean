module

public import DartLean.Slop.Divisibility.LeftOrePrincipalRight
public import DartLean.RingProperties.P_65.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101098` — ¬ primitive on some side ∧ right PID ∧ left Ore domain ⟹ left PID

DaRT readable: "ring is not primitive on the left and right AND ring is principal ideal domain on
the right AND ring is Ore domain on the left ===> ring is principal ideal domain on the left",
i.e. the hypothesis is that `R` fails to be primitive on at least one side.

**Citations**: R. A. Beauregard, *Left Ore principal right ideal domains*, Proc. Amer. Math. Soc.
102 (1988) 459–462, Theorem 8 (`T_101098/CITE_2.yaml`: a left Ore principal right ideal domain is
a principal left ideal domain or left primitive) and Theorem 14 (`T_101098/CITE.yaml`: … or right
primitive).

**Proof, not left primitive** (`LeftOrePRI.isPrincipalIdealRing_of_not_P_74_left`).  Not left
primitive makes every atom `p` (`p R` a maximal right ideal; `R p` is then a maximal left ideal)
left bounded: the core of `R p` is nonzero.  `LeftOrePRI.isPrincipalIdealRing_of_bounded`
(Beauregard's Thm 7 + Cor. 6) then gives that every left ideal is principal.  Our proof of Thm 7
is self-contained: it replaces the factorization theory the paper cites (Beauregard 1974, Cohn
1987: lengths, similarity, bounds of atoms) by an elementwise duality between principal left
ideals over `R a` and right ideals over `a R`, and "an injective endomorphism of an Artinian
module is surjective"; see the module docstring of
`DartLean/Slop/Divisibility/LeftOrePrincipalRight.lean`.

**Proof, not right primitive** (`LeftOrePRI.isPrincipalIdealRing_of_not_P_74_right`).  For every
atom `p` the simple right module `R / p R` has a nonzero annihilator `U` (a two-sided ideal inside
`p R`).  Then `U ⊆ R p` (`LeftOrePRI.mul_mem_of_right_core`): otherwise `x p ≡ 1 (mod U)` for
some `x`, and the right Noetherian ring `R / U` is Dedekind-finite (shown elementwise with the
ascending chain of right ideals `{q | xⁿ q ∈ U}`), so `p x ≡ 1`, i.e. `1 ∈ p R`.  So every atom is
left bounded, and `LeftOrePRI.isPrincipalIdealRing_of_bounded` applies.  This replaces
Beauregard's route through his Thm 12 (left and right bounds agree, via Cohn 1987, Prop. 6.2).
-/

variable {R : Type u} [Ring R]

/-- **T_101098** (side codes `¬1 ∧ 3 ∧ 2 ⟹ 2`): *not primitive on both sides ∧ right PID ∧ left
Ore domain ⟹ left PID* (Beauregard 1988, Thms 8 and 14). -/
@[dart_ring_theorem]
theorem T_101098 :
    ¬ (P_74.{u}.left R ∧ P_74.{u}.right R) ∧ P_65.right R ∧ P_69.left R → P_65.left R := by
  rintro ⟨h74, ⟨-, hpir⟩, h69⟩
  have : IsDomain R := h69.1
  refine ⟨h69.1, ?_⟩
  rcases not_and_or.mp h74 with h | h
  · exact LeftOrePRI.isPrincipalIdealRing_of_not_P_74_left h69 h
  · exact LeftOrePRI.isPrincipalIdealRing_of_not_P_74_right h69 h

end DartLean
