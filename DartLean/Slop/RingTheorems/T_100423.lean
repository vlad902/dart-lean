module

public import DartLean.Slop.Injectivity.PIRSimpleInjective

@[expose] public section

universe u

namespace DartLean

/-! # `T_100423` — a principal ideal ring (both sides) is simple-injective (both sides)

**Ingredients in the literature.**  A. W. Goldie, *Non-commutative principal ideal rings*, Arch.
Math. 13 (1962) 213–221, Theorem C (= C. Faith, *Algebra II: Ring Theory*, Grundlehren 191,
Springer 1976, 20.37): a Noetherian principal ideal ring is a finite product of prime rings and
Artinian primary rings; and Faith, *Algebra II*, 25.4.6B (Köthe–Asano–Nakayama): an Artinian
two-sided principal ideal ring is QF.

**Proof** (`PIRSimpleInjective.P_107_left_and_right_of_isPrincipalIdealRing`).  The product
decomposition is not built: simple-injectivity is checked elementwise (`R b` minimal and
`l(a) ⊆ l(b)` ⟹ `b ∈ a R`) and glued along a single ring direct factor `R ⧸ P jˢ` that the
minimal left ideal `R b` lives in, where `N = ⋂ P i` is the largest nilpotent ideal split into
comaximal primes.  A factor with zero nilpotent radical is prime Noetherian, hence
simple-injective (`SimpleInjectiveRules.P_107_left_and_right_of_semiprime`); otherwise Goldie's
Lemma 3.5 argument (with Johnson's third theorem replacing irreducibility) makes it Artinian, and
`T_100200_PIR` makes it QF.

**Statement vs. entry.**  Same as the entry.  Both sides of the PIR hypothesis are needed for a
given side of the conclusion: `K[X;α]/(X²)` with `[K : α(K)] = 2` is a left PIR, Artinian, and not
left simple-injective. -/

variable {R : Type u} [Ring R]

/-- **T_100423** (side codes `1 ⟹ 1`): *principal ideal ring (both sides) ⟹ simple-injective (both
sides)*. -/
@[dart_ring_theorem]
theorem T_100423 : P_66.left R ∧ P_66.right R → P_107.left R ∧ P_107.right R := by
  rintro ⟨h66l, h66r⟩
  have : IsPrincipalIdealRing R := h66l
  have : IsPrincipalIdealRing Rᵐᵒᵖ := h66r
  exact PIRSimpleInjective.P_107_left_and_right_of_isPrincipalIdealRing

end DartLean
