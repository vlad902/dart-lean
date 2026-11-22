module

public import DartLean.Slop.Regular.StablyFiniteLifting
public import DartLean.Slop.RingProperties.P_96.Def
public import DartLean.RingProperties.P_42.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100089` — a (left or right) quasi-duo ring is stably finite

**Citation** (`T_100089/CITE.yaml`): T. Y. Lam, *Exercises in Classical Ring Theory*, 2nd ed.,
Springer (2003), comment to Ex. 20.9, p. 284: a right duo ring is stably finite, and it suffices
that the ring be right quasi-duo.

**Generalization over the entry.**  T_100089 states *right quasi-duo ⟹ stably finite* (side `3 ⟹ 0`,
with its mirror).  Here the hypothesis is the side-`4` disjunction *left or right quasi-duo*,
which packages the row and its mirror (and strengthens `T_469`, quasi-duo ⟹ Dedekind finite).

Proof (left-handed): every maximal left ideal `M` is two-sided, so `R ⧸ M` is a division ring,
hence stably finite; stable finiteness lifts to `R` (`isStablyFiniteRing_of_forall_isMaximal`). -/

variable {R : Type u} [Ring R]

/-- Left-handed core of `T_100089`: a left quasi-duo ring is stably finite. -/
theorem P_42_of_P_96_left (h : P_96.left R) : P_42 R := by
  dsimp [P_96, RingProperty.left] at h
  refine isStablyFiniteRing_of_forall_isMaximal fun M hM => ?_
  have : M.IsTwoSided := ⟨fun b hx => h M hM _ hx b⟩
  exact ⟨M, this, le_rfl,
    isStablyFiniteRing_of_isDivisionRing (isDivisionRing_quotient_of_isMaximal M hM)⟩

/-- **T_100089** (DaRT side codes `4 ⟹ 0`): *quasi-duo on the left or right ⟹ stably finite*. -/
@[dart_ring_theorem]
theorem T_100089 : P_96.left R ∨ P_96.right R → P_42 R := by
  rintro (h | h)
  · exact P_42_of_P_96_left h
  · exact (P_42.symmetric_iff R).mpr (P_42_of_P_96_left (R := Rᵐᵒᵖ) h)

end DartLean
