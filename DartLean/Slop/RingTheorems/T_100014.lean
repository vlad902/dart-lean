module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_167.Countable

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is countable `===>` ring is NOT torch."*

**Why it is worth adding.** DaRT reaches `lacks PROP_000167` by only three *active* routes:
`LOG_000504`'s contrapositive (not FGC), `LOG_000535` (Krull dimension `0`) and `LOG_000547`
(`π`-regular `∧` commutative). Two further rules of this shape exist but are switched **off**
upstream — `LOG_000518` (local) and `LOG_000534` (reduced), both `active: false` — so the live
base is thinner than one might expect. Countability is an independent fourth
source, and it is the sharpest of them: it is what explains why both torches DaRT records
(`RING_000145`, `RING_000146`) have to be built over `Frac(ℂ[[x^ℚ]])`, and why every
witness-hungry `MP_*` cell of `PROP_000167` needs an uncountable ring
(`DartLean/Slop/RingProperties/P_167/Meta.lean`).

**Proof.** `not_P_167_left_of_P_149` (`DartLean/Slop/RingProperties/P_167/Countable.lean`), which
uses only clauses (1), (2) and (5) of `PROP_000167` — not Bézout, not the `h`-local clause. Let
`R` be a countable torch with minimal prime `P`. `P` is the nilradical, so a nonzero `x ∈ P` is
nilpotent; `Ann(x) ⊆ 𝔪` for some maximal `𝔪`, so `x/1 ≠ 0` in the countable `A := R_𝔪`, which by
clause (5) is an almost maximal valuation ring. Hence `A ⧸ (x/1)` is a countable *maximal*
valuation ring, so Artinian; `x/1` is nilpotent, so every prime of `A` comes from one of
`A ⧸ (x/1)` and is therefore maximal. In particular `P·A` is maximal, giving `P = 𝔪`, and since
`P` sits inside every prime of `R` that makes `𝔪` the unique maximal ideal — `R` is local,
contradicting clause (1).

**Relation to `T_100008`.** `T_100014` does **not** literally invoke `T_100008`, and should not:
the almost-maximal clause of `PROP_000167` hands one *pairwise* solvability of congruence
systems over `A ⧸ (x/1)` (`IsMaximalCongruence`), not linear compactness, so the directly
applicable form of the Shores–Wiegand bound is `isArtinianRing_of_congruenceSolvable`. That is
the sibling of `T_100008`'s `isArtinianRing_of_isLinearlyCompact`; both are one-line corollaries
of the shared core `isArtinianRing_of_no_chain` in `DartLean/Slop/Completion/CountableMaximal.lean`, so the
two rules do rest on the same theorem even though neither Lean proof calls the other. (Routing
through `T_100008` is possible — pairwise solvability of every finitely solvable system makes a
maximal ring linearly compact — but it is a strict indirection, and `P_170.left` is not the
hypothesis the torch axioms supply.)

**Not an iff, no hypothesis to drop, and no statable strengthening.** `variety: 0` is right:
uncountability is nowhere near sufficient for being a torch (`ℝ` is an uncountable field).
`PROP_000149` is the only hypothesis, so there is nothing to weaken inside DaRT's vocabulary —
the mathematical generalization, as for `T_100008`, is `|R| < 𝔠`, which `149` is the only
cardinality column able to approximate. `symmetric: true` since both properties are symmetric.

**Citation: `[]`.** `T_100008`'s Shores–Wiegand bound is an ingredient, not a source for this
statement: no reference consulted states that torch rings are uncountable, and the assembly above
(torch clauses ⟹ a nilpotent element surviving in a localization ⟹ Artinian quotient ⟹ locality)
is this repo's, so citing `PUB_000289` here would attribute a result its authors do not state and
would materially reprove. Checked: Shores & Wiegand's own Theorem 6.9 is about `|R| < 𝔠` FGC
rings and never mentions torches; Facchini, *On the structure of torch rings*, Rocky Mountain J.
Math. constructs torches over `Frac(ℂ[[x^ℚ]])` and
over maximally complete fields but records no cardinality obstruction. The cross-reference to
`T_100008` belongs in this docstring rather than in `LOG.yaml`'s `citation` field, which takes
`CITE_<k>` names only. -/
@[dart_ring_theorem]
theorem T_100014 : P_149 R → ¬ P_167.left R :=
  not_P_167_left_of_P_149

end DartLean
