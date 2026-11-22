module

public import DartLean.Ring
public import DartLean.Slop.Radicals.PrimeRadical

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- *"ring is 2-primal AND has Nilpotents `X` `===>` has prime radical `X`."*

It is a free-variable *value* transfer, the `LOG_000545` shape (`ring_subset_deduced(X, ·)` in both
a hypothesis and the conclusion), and is stated in Lean as the one set equation both rows read off.

**Why it is worth adding.**  Where `T_100029` only ever produces `$\{0\}$`, this rule
produces the *nonzero* prime radicals, which is the interesting half of `SUBSET_000011`.  163 rings
are recorded 2-primal and 112 of those have a recorded nilpotent set, against one recorded prime
radical; four of the new values are not `$\{0\}$` (`RING_000023`, `RING_000025`, `RING_000044`,
`RING_000170`).  *Corroboration:* `RING_000044` is the one ring recording both columns, is recorded
2-primal, and its two hand-entered values are the identical string `$S$` — the rule's conclusion.

**Citation.** Shin 1973, Proposition 1.11 (its proof is spelled out below).  No upstream
`PUB_<n>` exists for Shin in `dart_data`, so `PUB.yaml` beside this file is a *local* publication
record and `CITE.yaml` points `location: Proposition 1.11` at it.  `PROP_000034` carries
`citation: []` upstream and the same reference belongs there too — it is DaRT's own definition of
2-primal that Shin proves equivalent to the radical statement.

**Two `variety: 0` rows, not one `variety: 1` row — correcting the proposal.**  T_100029's row is
genuinely an `<==>` (`variety: 1`, like `LOG_000482`/`LOG_000485`: one hypothesis, a literal
value).  T_100030's row was transcribed with `variety: 1`, but its own `readable` string says `===>`,
and DaRT's only existing rule of this shape, `LOG_000545` (`semisimple AND composition length X
===> uniform dimension X`), is `variety: 0`.  `variety: 1` here would make the engine's
`logic_to_rulelist` re-derive *each* hypothesis from the conclusion — including `ring is 2-primal`
from the mere presence of a `SUBSET_000011` value, which is plainly false (every ring has a prime
radical).

The *mathematically* symmetric reading is nonetheless true, and is recorded the way DaRT already
records symmetric value transfers: as a **second `variety: 0` row** with the two subset slots
exchanged and the property hypothesis retained (`LOG_2.yaml`, the same equation).  That
is exactly `T_100037`'s pattern — its four rows are the two socle directions and the two
singular-ideal directions, each `variety: 0` — and it buys the reverse transfer without ever
letting the engine derive `PROP_000034` from a subset value.

**Strengthening.**  Both rows are proved, as one equation.  What is *not* proved here is Shin's genuine converse (a) ⟹ (b), recovering 2-primality from
`prime radical = nilpotents`: that is the nontrivial half of Proposition 1.11 (it goes through
Shin's `N(P)` and 1.10), and it is not needed for either row.  Half of it is already in the repo in
the `P_34 → P_33` direction (`T_147`).

**Sides.** `P_34` is a `SymmetricRingProperty`, and both `nilpotents` and `primeRadical` are
side-free, so `symmetric: true` as proposed. -/
@[dart_ring_theorem]
theorem T_100030 : P_34 R → (primeRadical R : Set R) = nilpotents R := fun h => by
  ext x
  refine ⟨fun hx => isNilpotent_of_mem_primeRadical hx, fun hx => ?_⟩
  refine mem_primeRadical.mpr fun P hP => ?_
  obtain ⟨Q, hQ, hQle⟩ := exists_isMinimalPrimeIdeal_le hP
  exact hQle (mem_of_isNilpotent (h Q hQ) hx)

end DartLean
