module

public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-! # `T_100039` — "socle is `{0}`" is literally the negation of `PROP_000100`

| file | DaRT row | Lean |
|------|----------|------|
| `LOG.yaml`   | `LOG_000549` (side 2, `SUBSET_000008` Left socle)  | `T_100039` |
| `LOG_2.yaml` | `LOG_000550` (side 3, `SUBSET_000007` Right socle) | `T_100039_op` |

**`citation: []`, and this is the narrow definitional case where that is right** — the two rows
already carry `citation: []` upstream, and the added direction needs no more justification than
the recorded one. `PROP_000100` *is* "nonzero socle": its DaRT definition is "Nonzero right
socle", formalized here (left-handed convention) as `P_100.left R := socle R ≠ ⊥`, and
`SUBSET_000008` is "Left socle", the sum of all minimal left ideals, i.e. `socle R`. So the
hypothesis `ring_deduced("lacks",2,100)` unfolds to `¬ (socle R ≠ ⊥)` and the conclusion
`ring_subset_deduced("$\{0\}$",8)` to `socle R = ⊥`. The two are the same proposition up to
`not_not`; there is no ring theory in either direction, which is exactly why the converse costs
nothing. (Compare `T_100009`, the other definitional entry, and `T_100038`, which is definitional
in DaRT's own words the same way.)

**Why the flip is safe, which is the part that is not automatic.** `variety: 1` makes DaRT run
`logic_to_rulelist(concs, hyps)`, deriving *each* hypothesis from the conclusion — the trap that
forces `variety: 0` on `T_100037`'s rows and on **T_100036**. Here each rule has a **single**
hypothesis, so the only rule that machinery can manufacture is the honest converse; and the
contrapositive machinery skips these rows anyway, since `souffle_utils.negate()` refuses
non-`ring_deduced` atoms.

**What it buys.** The engine can currently go only from the *property* cell to the *subset* cell.
The reverse — a ring whose socle has been computed before its socle property was classified,
which is the usual order of work — is the common case; T_100039 records one such cell today
(`RING_000125`, right socle `$\{0\}$` with no `PROP_000100` value on the right).

**No strengthening beyond what T_100039 proposes.** The rows stay two and stay side-separated: left
and right socle genuinely differ (which is why `PROP_000100` is `symmetric: false` and why
`LOG_000549`/`550` are a hand-written pair rather than a mirrored rule), so there is nothing to
merge. Nothing weaker than `Ring R` is needed; both statements are `not_not` on `socle R ≠ ⊥`.
-/

/-- **`T_100039`** (`LOG_000549` at `variety: 1`): *"ring is not nonzero socle on the left
`<==>` has Left socle `$\{0\}$`."*

`P_100.left R` is `socle R ≠ ⊥` by definition, so this is `not_not`. -/
@[dart_ring_theorem]
theorem T_100039 : ¬ P_100.left R ↔ Ring.socle R = ⊥ := not_not

/-- **`T_100039_op`** (`LOG_000550` at `variety: 1`): *"ring is not nonzero socle on the right
`<==>` has Right socle `$\{0\}$`."*

`P_100.right R` is `P_100.left Rᵐᵒᵖ`, i.e. `socle Rᵐᵒᵖ ≠ ⊥`; DaRT's right-hand socle cell is
this repo's `Rᵐᵒᵖ` reading of `SUBSET_000007`, exactly as in `T_100037`. -/
theorem T_100039_op : ¬ P_100.right R ↔ Ring.socle Rᵐᵒᵖ = ⊥ := not_not

end DartLean
