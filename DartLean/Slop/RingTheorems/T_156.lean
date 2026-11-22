module

public import DartLean.Slop.RingProperties.P_101.Def
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000156`: "ring is essential socle on the right ===> ring is nonzero socle on the
right". Both properties are stated for the *left* socle per this repo's convention.

**DART's rule is false as literally stated, and the `[Nontrivial R]` hypothesis below is ours,
not DART's.** The implication fails for exactly one ring, the zero ring:

* `PROP_000101` (essential socle) holds **vacuously** in `R = 0`: `Ideal 0` has the single
  element `⊥ = ⊤`, so there is no `K ≠ ⊥` to test. This is the standard convention — every
  definition of essentiality in the literature (e.g. Lam, *Lectures on Modules and Rings* §3)
  quantifies over *nonzero* submodules, so `0 ⊆ᵉ 0` holds.
* `PROP_000100` (nonzero socle) **fails** in `R = 0`: `IsSimpleModule R p` requires
  `Nontrivial p`, so `{p | IsSimpleModule R p}` is empty and `socle 0 = sSup ∅ = ⊥`.

So `P_101.left 0` is true while `P_100.left 0` is false — a genuine counterexample to the rule
as quantified over all unital rings, not a gap in this formalization. The same objection
applies verbatim to DART's own statement of `LOG_000156` if the zero ring is admitted.

Under `[Nontrivial R]` the rule is true and the proof is immediate: `⊤ = R` is a nonzero left
ideal, so essentiality of the socle gives `socle R ⊓ ⊤ = socle R ≠ ⊥`. -/
@[dart_ring_theorem]
theorem T_156 [Nontrivial R] : P_101.left R → P_100.left R := by
  dsimp [P_101, P_100, IsEssential, Ring.socle]
  intro h hbot
  exact h ⊤ (by simp) (by rw [inf_top_eq, hbot])

end DartLean
