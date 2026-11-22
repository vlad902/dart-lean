module

public import DartLean.Slop.Socle.MaxRingPrincipal
public import DartLean.Slop.RingProperties.P_148.Def
public import DartLean.Slop.RingProperties.P_9.Def
public import DartLean.RingProperties.P_66.Def
public import DartLean.RingProperties.P_3.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is prime AND ring is principal ideal ring on the right AND ring is max ring on the
right `===>` ring is simple."*

**Source.** Tuganbaev, *Rings Close to Regular*, Proposition 26.13(1) (p. 218) — DaRT's
`CITE_000222`, already attached upstream to `LOG_000392`, which is part (2) of the same
proposition and is formalized here as `T_392`.

**Handedness.** DaRT's rule would read `has(0,9) ∧ has(3,66) ∧ has(3,148) ⟹ has(0,3)`. `P_66`
(principal ideal ring) and `P_148` (max ring) both carry side code `3` ("on the right"); since
every one-sided hypothesis here carries the *same* side, the left-handed reading below (`.left`
throughout, per this repo's convention) is the honest mirror image of the rule, exactly as for
`LOG_000392`/`T_392`. `P_9` (prime) and `P_3` (simple) are symmetric.

**`Nontrivial` is an addition to DaRT's rule.** DaRT assumes all rings are nontrivial and so does
not state it; this formalization does not, and `IsSimpleRing` demands nontriviality, so it is
added as a hypothesis.

**The Lean theorem proved is strictly stronger than both this rule and its source.** The general
statement is `DartLean.MaxRingPrincipal.isSimpleRing_of_prime` in
`DartLean/Slop/Socle/MaxRingPrincipal.lean`, and it weakens Tuganbaev's hypotheses in three ways:

* Tuganbaev assumes *prime right Goldie*; the proof needs only primeness plus the ascending chain
  condition on (one-sided) annihilators. **Finite uniform dimension is never used**, so the
  Goldie hypothesis can be dropped. (The version below uses `IsNoetherianRing`, which
  `IsPrincipalIdealRing` supplies for free, but the general theorem is stated with that as its
  only chain hypothesis.)
* Tuganbaev assumes *every ideal is a principal right ideal*; only the **two-sided** ideals need
  to be principal as one-sided ideals, which is a much weaker demand. So `P_66` in the rule above
  could be replaced by "every two-sided ideal is principal as a left ideal", a property DaRT does
  not currently have.
* Tuganbaev's proof runs through the classical quotient ring `Q` and Goldie's theorem; the proof
  here runs through the colimit of `R --·d--> R --·d--> ⋯` and needs neither `Q`, nor the Ore
  condition, nor Goldie's theorem.

**Why it is worth adding.** `LOG_000392` covers only the *domain* case, and cannot reach rings
with zero divisors: `M₂(k)` is a prime principal ideal ring and a max ring which is not a domain,
so no rule with a `PROP_000008` hypothesis applies to it. -/
@[dart_ring_theorem]
theorem T_100042 [Nontrivial R] : P_9 R ∧ P_66.left R ∧ P_148.left R → P_3 R := by
  dsimp [P_9, P_66, P_148, P_3]
  rintro ⟨hprime, hpir, hmax⟩
  have : IsPrincipalIdealRing R := hpir
  exact MaxRingPrincipal.isSimpleRing_of_prime hprime
    (fun D => (Submodule.IsPrincipal.principal (TwoSidedIdeal.asIdeal D)).imp fun _ hd => hd) hmax

end DartLean
