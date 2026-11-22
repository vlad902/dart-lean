module

public import DartLean.RingProperties.P_63.Def
public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.RingProperties.P_170.Def
public import DartLean.Slop.Completion.CountableMaximal

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- *"ring is countable AND ring is linearly compact on the left `===>` ring is Artinian on the
left."*

**Why it is worth adding.** DaRT records only the *forward* implication, `LOG_000519`
(*"ring is Artinian on the right `===>` ring is linearly compact on the right"*). Under
countability it reverses. Exactly four active rules mention `PROP_000170` — `LOG_000519`,
`LOG_000520` (`⟹ PROP_000085`), `LOG_000521` (`⟹ PROP_000025`) and `LOG_000522`
(`PROP_000170` side 4 `∧ PROP_000001 ⟺ PROP_000171`) — and none of them has `PROP_000149`
among its hypotheses, so a cardinality hypothesis has no route to a chain condition anywhere in
the base. Ring-table impact is `0` new
cells — of DaRT's 216 rings, every recorded (countable, linearly compact) side-instance already
carries Artinian on the matching side, and, equally, the table holds **no counterexample**. The
value of the row is prospective, not cell-filling.

**Proof.** `isArtinianRing_of_isLinearlyCompact` (`DartLean/Slop/Completion/CountableMaximal.lean`), i.e.
Shores & Wiegand's step 2 in the proof of Theorem 6.9 (p. 171) extracted from its FGC context:
from a strictly decreasing chain `A 0 ⊋ A 1 ⊋ ⋯` of ideals pick `a n ∈ A n \ A (n+1)` and read a
bit sequence `b : ℕ → Bool` as the system `x ≡ ∑_{i < n} b i · a i (mod A n)`; the `n`-th partial
sum solves every congruence of index `≤ n` (because `a i ∈ A i ⊆ A m` for `i ≥ m`), so the system
is finitely solvable, hence solvable; and two bit sequences first differing at `m` give solutions
differing by `± a m` mod `A (m+1)`, hence distinct. So `2 ^ ℵ₀ ≤ |R|`. Neither commutativity nor
uniseriality is used. Shores & Wiegand themselves attribute the argument to Corollary 3.6 of
E. Matlis, *Decomposable modules*, Trans. Amer. Math. Soc. **125** (1966) 147–179; DaRT carries
no publication record for that paper, so `CITE.yaml` points at the Shores–Wiegand form
(`PUB_000289`, which DaRT already uses for `LOG_000538` via `CITE_000547`).

**Stated on the left**, per this repo's left-handed convention; `symmetric: false` in `LOG.yaml`
makes the right-hand mirror (the side-`3` shape the rule was originally written in) a derived rule,
and the engine confirms both variants are `NEW`.

**Strengthening, relative to the cited source.** Shores & Wiegand state their step for a ring in
which every *pairwise* solvable system is solvable — a **maximal** ring, DaRT's `PROP_000171`
modulo commutativity, formalized here as `CongruenceSolvable`. That is strictly stronger than
linear compactness (finite solvability implies pairwise solvability, so maximal `⟹` linearly
compact), and their own system is finitely solvable, so the weaker `PROP_000170` hypothesis
carries the argument unchanged. Recording the rule in the maximal-ring shape instead would be a
mistake as well as weaker: `has(0,149) ∧ has(0,171) ⟹ has(2,63)` comes back `SUBSUMED` once this
rule is in the base, since `LOG_000522` already identifies `PROP_000171` with commutative
`PROP_000170`. The same goes for the corollary *"a countable maximal
valuation ring is Artinian"* (`has(0,149) ∧ has(0,164) ⟹ has(2,63)`): `SUBSUMED`, via
`LOG_000531` → `LOG_000522` → this rule.

**It is not an iff, and both hypotheses are needed** — each witnessed by DaRT's own ring table:
* `variety: 0`: any uncountable field is Artinian and not countable, so `PROP_000063` does not
  return `PROP_000149`.
* Drop `PROP_000149`: `RING_000084` (the `2`-adic integers `ℤ₂`) is recorded linearly compact,
  uncountable and **not** Artinian; likewise `RING_000027` (`ℝ[[x]]`), `RING_000064`
  (`ℚ[[x², x³]]`) and `RING_000184` (`ℚ[[X]]`).
* Drop `PROP_000170`: `RING_000001` (`ℤ`) is countable and not Artinian.

**Generalization not statable in DaRT.** The argument bounds `|R|` below by `2 ^ ℵ₀`, so the true
hypothesis is `|R| < 𝔠` (Shores & Wiegand's own `|R| < c`), of which `PROP_000149` is the special
case DaRT can express — `149` is the only cardinality column in the base. -/
@[dart_ring_theorem]
theorem T_100008 : P_149 R ∧ P_170.left R → P_63.left R :=
  fun ⟨h149, h170⟩ ↦ p63_left_of_p149_of_p170_left h149 h170

end DartLean
