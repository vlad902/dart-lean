module

public import DartLean.Slop.QuasiFrobenius.CogeneratorSemilocal

@[expose] public section

universe u

namespace DartLean

/-! # `T_100131` — a semilocal cogenerator ring is self-injective (Faith–Walker)

**Citation** (`T_100131/CITE.yaml`): C. Faith, *Algebra II: Ring Theory*, Grundlehren 191
(1976), Exercise 19.21(m), p. 71: *"(Faith–Walker) If R is a cogenerator in mod-R, and if R is
semilocal, then R is right selfinjective."*  The proof is in C. Faith and E. A. Walker,
*Direct-sum representations of injective modules*, J. Algebra **5** (1967) 203–221, Theorem 4.1
and Corollary 4.2.

**Statement vs. entry.**  This is the entry as stated, with no extra hypotheses.  `Nontrivial`
is not needed.  The work is in `DartLean/Slop/QuasiFrobenius/CogeneratorSemilocal.lean`, which proves the
left-handed form `CogenSemilocal.injective_of_p102_of_p24`.  Its proof replaces Faith–Walker's
projective-cover facts with a primeness and counting argument on the cores of maximal left
ideals.  The right-handed DaRT row follows by applying it to `Rᵐᵒᵖ`. -/

variable {R : Type u} [Ring R]

/-- **Left-handed T_100131**: a semilocal left cogenerator ring is left self-injective. -/
theorem T_100131_left (h : P_102.{u}.left R ∧ P_24 R) : P_80.left R :=
  CogenSemilocal.injective_of_p102_of_p24 h.1 h.2

/-- **T_100131** (Faith–Walker): a right cogenerator ring that is semilocal is right
self-injective. -/
@[dart_ring_theorem]
theorem T_100131 (h : P_102.{u}.right R ∧ P_24 R) : P_80.right R :=
  T_100131_left (R := Rᵐᵒᵖ) ⟨h.1, P_24.symmetric h.2⟩

end DartLean
