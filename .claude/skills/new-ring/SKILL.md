---
name: new-ring
description: "Use when adding a new formalized DART ring (RING_<n>) to this repo. Trigger on \"add ring R_<n>\", \"formalize ring <n>\", \"new ring <name>\", or similar."
---

# New Ring

Scaffold a new `R_<n> : Type` for DART's `RING_<n>` under
`DartLean/Slop/Rings/R_<n>/` (see below — **new AI-generated work goes in
`Slop`, not the top-level `DartLean/Rings/`**), matching the pattern
already established by `R_1` (`DartLean/Rings/R_1/Def.lean`,
`DartLean/Rings/R_1/Properties.lean`).

## 0. Gather context first

- Get the DART id (`n`) and, if known, the ring's name/description.
- Check **both** `DartLean/Rings/R_<n>/` (reviewed) and
  `DartLean/Slop/Rings/R_<n>/` (not yet reviewed) for whether this ring
  already exists — the user manually moves files from the latter to the
  former as they're cleaned up, so either location is live.
- Read the DART description of the ring. It may not have one and just have
  a citation, or it may have an expanded details page under `db/ringapp/ring/RING_<n>/RING_<n>_details.html`.
  If the description of the ring is ambiguous, do not guess. Report that.
  In general, if the description has a minor typo/error that is not present in the citation,
  formalize the version in the citation AND REPORT THAT ERROR. Divergences
  from dart should be logged in `docs/definition_deviations.md`
- Do not substitute an equivalent definition. Instead, formalize the definition
  as given in DART and then later prove the equivalence.

## 1. Create `DartLean/Slop/Rings/R_<n>/Def.lean`

Template, based on `DartLean/Rings/R_1/Def.lean`:

```lean
module

public import DartLean.Ring
-- public import <any extra Mathlib files needed for the instance/theorems below>

@[expose] public section

namespace DartLean

@[implicit_reducible]
def R_<n> := <underlying type, e.g. Int, ZMod p, Polynomial ℚ, Matrix (Fin n) (Fin n) F>

instance : <Ring/CommRing/DivisionRing/Field/etc.> R_<n> := <by unfold R_<n>; infer_instance or an instance term>

instance : Nontrivial R_<n> := <by unfold R_<n>; infer_instance or an instance term>

attribute [dart_ring] R_<n>

end DartLean
```

Every ring should include a Nontrivial instance — explicitly, even when the ring-class
instance is a `Field`/`DivisionRing` that already implies it.

`attribute [dart_ring] R_<n>` goes last in `Def.lean`, after the instances: it checks that
`Ring` and `Nontrivial` instances exist (and that the definition is sorry-free), so it can't sit
on the `def` itself.

The ring may be uniquely defined, or it may be parameterized (by a field, automorphism, number of indices, etc.)
NEVER pick a convenient parameter when formalizing a parameterized ring.
Instead collect DaRT's stated hypotheses on the parameter in an `R_<n>.Param`
structure and make the ring an **explicit function of it** (#2 is the only place
a concrete witness should appear — nothing else may unfold to it):
```lean
structure R_21.Param where            -- 1. DaRT: "a countable division ring k with an
  k : Type u                          --    endomorphism σ which isn't an automorphism"
  [ring : DivisionRing k]
  [countable : Countable k]
  σ : k →+* k
  not_surjective : ¬ Function.Surjective σ

attribute [instance] R_21.Param.ring R_21.Param.countable

/-- Vacuity guard: an empty `Param` would make every cell about this ring vacuously
true.  Prove it with an explicit witness; `@[dart_ring]` requires this instance. -/
instance R_21.Param.nonempty : Nonempty R_21.Param.{u} := ⟨…⟩   -- 2. witness: ℚ(X), X ↦ X²

@[implicit_reducible]
def R_21 (prm : R_21.Param.{u}) : Type u := SkewPolynomial prm.k                       -- 3.

noncomputable instance (prm : R_21.Param.{u}) : Ring (R_21 prm) :=
  inferInstanceAs (Ring (SkewPolynomial prm.k))

-- ... `Nontrivial` instance ...

attribute [dart_ring] R_21
```
`@[dart_ring]` requires a family to be indexed by exactly `R_<n>.Param`. A ring built from
another family's ring (`R_211 = R_210[t]`) reuses its parameters through an `abbrev`, so its own
facts can still quantify over `R_<n>.Param`:
```lean
/-- `R_211` is indexed by `R_210`'s parameters. -/
abbrev R_211.Param.{u} := R_210.Param.{u}

noncomputable def R_211 (prm : R_211.Param.{u}) : Type u := Polynomial (R_210 prm)
```
This is the convention for **every** parameterized ring, including a family whose
parameter appears in its recorded dimension/subset values or in its display name
(`$\mathbb Z/(p)$`, `$T_n(F_2)$`).  Do **not** bind the parameter with
`Classical.choice`: DaRT asserts its cells of *any* ring meeting the description, so
every cell is stated for an arbitrary `prm` (see step 2) — which also means a cell that
is wrong for some members can be refuted by exhibiting one, instead of just sitting
unprovable.

Mathlib's instances usually need their `Fact` side conditions keyed on `prm` before they
will fire — e.g. `instance R_9.factOneLt (prm : R_9.Param) : Fact (1 < prm.n) := ⟨prm.one_lt⟩`,
without which `Nontrivial (ZMod prm.n)` does not resolve.  Derive it from DaRT's stated
hypotheses where you can (`R_9.Param.one_lt` gets `1 < n` out of "divisible by two primes"); where
they genuinely don't give it, **nontriviality is the one hypothesis you may add to `Param` without
it being a finding** — DaRT does not consider the trivial ring at all (`RING_000102`'s `notes` call
`ℤ/(2)` "the smallest nontrivial ring with identity possible"), which is CLAUDE.md's standing
`Nontrivial` exception.  Every *other* hypothesis you find yourself needing is still a finding:
report it per step 0, don't bury it in `Param`.

Do not add extra hypothesis to the parameters, unless it is something like a DART typo
corrected in the citations (which should be logged/reported!)

Notes:

- `R_1`'s `def R_1 := Int` plus `instance : CommRing R_1 := Int.instCommRing` is
  the minimal shape — always include the `def` and the ring-class instance.
  Use `@[implicit_reducible]` on the `def` (matches `R_1`) so downstream
  `dsimp [R_<n>]` unfolds it.

## 2. Create `DartLean/Slop/Rings/R_<n>/Subsets.lean` and `Dimension.lean`

- The ring's DART subsets and dimensions are in the `dart_data` submodule (id zero-padded to 6
  digits); the type names are in `dart_data/db/ringapp/{subset,dimension}/*.yaml`:
```
cat dart_data/db/ringapp/ring/RING_000100/{subsets,dimensions}.yaml
grep -H name: dart_data/db/ringapp/{subset,dimension}/*.yaml
```

  **Prefer the subsets DART did not derive itself.** A subset row whose `reason`
  starts `Logic (rings)` is DART's engine restating a property cell it already
  holds (`has Left socle {0} <=== ring is not nonzero socle on the left` is just
  `PROP_000100` unfolded), and three quarters of the subset table is of that
  kind; `reason: null` means an editor entered the value directly.  Stating a
  derived row is not wrong, but it re-proves something the ring's `P_<m>.lean`
  already settles, so prefer the directly-entered ones.  Dimension rows carry no reason and all
  count.

  Add the theorems below if they're included in the list given above to a `Subsets.lean`, each
  tagged `@[dart_ring_fact]`.
  **The name is fixed per DART subset type** — `@[dart_ring_fact]` accepts only these names,
  and checks each against its statement, so a fact stated as, say, `R_<n>_socle_eq_bot` or `R_<n>_socle_mulOpposite_eq`
  does not count:

  | DART | canonical name | statement |
  | --- | --- | --- |
  | `SUBSET_000001` | `R_<n>_jacobson_eq` | `Ring.jacobson R_<n> = <ideal>` |
  | `SUBSET_000002` | `R_<n>_units_eq` | `units R_<n> = <set>` |
  | `SUBSET_000003` | `R_<n>_nilpotents_eq` | `nilpotents R_<n> = <set>` |
  | `SUBSET_000004` | `R_<n>_idempotents_eq` | `idempotents R_<n> = <set>` |
  | `SUBSET_000005` | `R_<n>_singularIdeal_op_eq` | `singularIdeal R_<n>ᵐᵒᵖ = <ideal>` |
  | `SUBSET_000006` | `R_<n>_singularIdeal_eq` | `singularIdeal R_<n> = <ideal>` |
  | `SUBSET_000007` | `R_<n>_socle_op_eq` | `Ring.socle R_<n>ᵐᵒᵖ = <socle>` |
  | `SUBSET_000008` | `R_<n>_socle_eq` | `Ring.socle R_<n> = <socle>` |
  | `SUBSET_000009` | `R_<n>_zeroDivisors_eq` | `zeroDivisors R_<n> = <set>` |
  | `SUBSET_000010` | `R_<n>_maximalIdeal_eq` | `IsLocalRing.maximalIdeal R_<n> = <ideal>` (`IsLocalRing.nonunitsIdeal` for a noncommutative ring) |
  | `SUBSET_000011` | `R_<n>_primeRadical_eq` | `primeRadical R_<n> = <ideal>` |

  Keep the canonical name whatever the right-hand side turns out to be: the fact
  that the socle is `⊥` belongs in `R_<n>_socle_eq`, not in an `..._eq_bot`
  variant.  Note DART splits the socle and the singular ideal into a **left** and
  a **right** subset type (8/6 and 7/5), so each is its own cell and each needs
  its own theorem — `_op_eq` on `R_<n>ᵐᵒᵖ` is the right-handed one, including for
  a commutative ring where it is a one-line transfer.
  The left-hand side may be coerced (`(Ring.jacobson R_<n> : Set R_<n>) = …`).
  If one is too difficult to prove, leave it `sorry` **without** `@[dart_ring_fact]` (the
  attribute rejects `sorry`), with a docstring explaining what's missing; prefer that to leaving it out.

  `units`/`zeroDivisors`/`idempotents`/`nilpotents` are the helper `abbrev`s
  defined in `DartLean/Ring.lean` — import it (already done above) rather
  than redefining these.

```lean
@[dart_ring_fact]
theorem R_<n>_jacobson_eq : Ring.jacobson R_<n> = ⊥ := by
  ...
```

- The dimension facts go in a `Dimension.lean` file, again tagged `@[dart_ring_fact]` and under
  fixed names:

  | DART | canonical name | statement |
  | --- | --- | --- |
  | `DIM_000001` | `R_<n>_krullDim_eq` | `ringClassicalKrullDim R_<n> = <dim>` |
  | `DIM_000002` | `R_<n>_length_eq` / `R_<n>_length_op_eq` | `Module.length R_<n> R_<n> = <length>` |
  | `DIM_000003` | `R_<n>_card_eq` | `Cardinal.mk R_<n> = <cardinal>` |
  | `DIM_000004` | `R_<n>_globalDimension_eq` / `R_<n>_globalDimension_op_eq` | `globalDimension R_<n> = <dim>` |
  | `DIM_000005` | `R_<n>_weakGlobalDim_eq` | `weakGlobalDim R_<n> = <dim>` |
  | `DIM_000006` | `R_<n>_udim_eq` / `R_<n>_udim_op_eq` | `udim R_<n> R_<n> = <dim>` |
  | `DIM_000007` | `R_<n>_loewyLength_eq` / `R_<n>_loewyLength_op_eq` | `loewyLengthLeft R_<n> = <dim>` |

  `DIM_000001` is stated with `ringClassicalKrullDim` for every ring. For a commutative ring,
  prove it from Mathlib's `ringKrullDim` with
  `rw [ringClassicalKrullDim_eq_ringKrullDim]`.  `DIM_000003` is stated with `Cardinal.mk`
  even for a finite ring (`rw [Cardinal.mk_fintype, …]` from a `Fintype.card` lemma).
  `DIM_000002`/`4`/`6`/`7` are **one-sided** in DART — two cells, so
  the bare name is the left value and `_op_eq` (on `R_<n>ᵐᵒᵖ`) the right one, and
  both are wanted even when the ring is commutative.  `DIM_000001`/`3`/`5` are
  symmetric: one theorem settles the cell (a second, `_op_`, statement is fine
  but scores nothing extra).  The right-hand side is always stated about `R_<n>ᵐᵒᵖ`
  (`loewyLengthLeft R_<n>ᵐᵒᵖ`, not `loewyLengthRight R_<n>`), as `@[dart_ring_fact]` requires.
- If a `well_defined`/transfer proof for a related property is needed,
  look at how existing properties prove theirs (`rg -n well_defined DartLean`) before
  searching Mathlib from scratch.

Note that for both `Subsets.lean` and `Dimension.lean`, the final theorems noted above should live in those files.
The theory to get there can be placed in another file if desirable, or mutual lemmas can be factored out, but the final theorems should always be placed in those specific files.
State them in the `DartLean` namespace itself, not in a `R_<n>`/`R<n>` sub-namespace — the theory
helpers are what that sub-namespace is for.

For a **parameterized** ring the canonical name is unchanged; the fact simply takes the
parameter as its first explicit argument, and DaRT's recorded value is stated in terms of
it — a parameter-free value stays parameter-free:

```lean
@[dart_ring_fact]
theorem R_16_length_eq (prm : R_16.Param) :
    Module.length (R_16 prm) (R_16 prm) = prm.n * (prm.n + 1) / 2
@[dart_ring_fact]
theorem R_16_krullDim_eq (prm : R_16.Param) : ringClassicalKrullDim (R_16 prm) = 0
```

## 3. Wire it into `DartLean.lean`

Add:

```lean
import DartLean.Slop.Rings.R_<n>.Def
```

It does not have to be sorted, just append it to the end to save effort.

## 4. (Optional) Prove a property on this ring

**Only prove directly-input facts, not derived ones.** A fact (one side of a
row in the ring's `properties.yaml`) is *derived* when its `reason_left`/
`reason_right` starts with `Logic`, `relationlogic`, `ringspeclogic` or
`symmetry with`: DART's logic-rule engine deduced it from other facts (a
`Logic` reason cites the `LOG_<n>` rule used). Any other reason, or none,
means an editor asserted the fact directly ("input"). Once `T_<n>` theorems exist
for the relevant logic rules (see the `new-ring-theorem` skill), every
derived fact follows for free by transitive closure from the
input facts — so formalizing a derived fact by hand duplicates
work the logic rules already do. **Only formalize the input ones.**

Find `R_<n>`'s directly-input facts with (id zero-padded to 6 digits):

```
python3 -c '
import re, sys, yaml
derived = re.compile(r"(logic|relationlogic|ringspeclogic|symmetry with)", re.I)
rows = yaml.safe_load(open(f"dart_data/db/ringapp/ring/{sys.argv[1]}/properties.yaml"))
for pid, r in sorted(rows.items()):
    sides = [s for s in ("left", "right") if r[f"has_on_{s}"] is not None
             and not derived.match((r[f"reason_{s}"] or "").strip())]
    if sides:
        print(pid, r["has_on_left"], r["has_on_right"], "input:", *sides)
' RING_000001
```

**Property proof files always go under `Slop`, regardless of where `R_<n>`
itself lives.** The proof is new AI-generated work even when the ring
definition it's about has already been reviewed and promoted to
top-level `DartLean/Rings/R_<n>/` — so put it under
`DartLean/Slop/Rings/R_<n>/` (importing `R_<n>`'s `Def.lean` from wherever it
actually lives, top-level or `Slop`) rather than nesting the proof alongside a
top-level ring. It's normal for `DartLean/Slop/Rings/R_<n>/` to contain only
proof files with no `Def.lean` of its own when `R_<n>` is already reviewed.

**Which file:** short proofs (≤ ~175 lines) go in `R_<n>/Properties.lean`, one
`section … end` per property inside its single `namespace DartLean` (create the file if
absent). A longer proof gets its own `R_<n>/P_<m>.lean`. A proof that a helper file of the
ring (`Subsets.lean`, `Dimension.lean`, …) imports also gets its own `P_<m>.lean`, since
putting it in `Properties.lean` would create an import cycle.

**Naming convention: one theorem per DART cell, with the side and the
verdict in the name.**

| what is proved | theorem name |
| --- | --- |
| `P_<m> R_<n>` (symmetric property, DART says it holds) | `P_<m>_R_<n>` |
| `¬ P_<m> R_<n>` (symmetric property, DART says it lacks) | `not_P_<m>_R_<n>` |
| `P_<m>.left R_<n>` | `P_<m>_left_R_<n>` |
| `¬ P_<m>.left R_<n>` | `not_P_<m>_left_R_<n>` |
| `P_<m>.right R_<n>` | `P_<m>_right_R_<n>` |
| `¬ P_<m>.right R_<n>` | `not_P_<m>_right_R_<n>` |

Tag each one `@[dart_ring_property]`. The name must match the statement exactly — the
attribute checks it (name, polarity, side, ring, and that a symmetric property is stated without a
side and a one-sided one with one) and fails the build on a mismatch.  On a **parameterized** ring the name is again
unchanged and the statement quantifies over the parameter:
`theorem P_<m>_R_<n> (prm : R_<n>.Param) : P_<m> (R_<n> prm)`.
**Never state a conjunction of a `.left` and a `.right` claim**: those are two DART
cells, they get a theorem each, so that one side being `sorry` leaves the other
side's status alone.

**If `P_<m>` is a `SymmetricRingProperty`** (see the `new-ring-property`
skill for how that's decided), `.left`/`.right` coincide, so `P_<m> R_<n>`
works directly — one cell to settle, matching `has_on_left`/`has_on_right`
(which will agree). Follow `P_1_R_1` in `DartLean/Rings/R_1/Properties.lean`
(the template below is a standalone `P_<m>.lean`; in `Properties.lean` only the
`section` body is added):

```lean
module

public import DartLean.RingProperties.P_<m>.Def  -- or DartLean.Slop.RingProperties.P_<m>.Def if P_<m> is still in Slop
public import DartLean.Rings.R_<n>.Def  -- or DartLean.Slop.Rings.R_<n>.Def if R_<n> is still in Slop

@[expose] public section

namespace DartLean

@[dart_ring_property]
theorem P_<m>_R_<n> : P_<m> R_<n> := by
  dsimp [P_<m>, R_<n>]
  <proof — infer_instance, or a tactic proof of the unfolded predicate>

end DartLean
```

or, if DART records `R_<n>` as lacking `P_<m>`,
`theorem not_P_<m>_R_<n> : ¬ P_<m> R_<n> := by ...`.

**If `P_<m>` is a plain (non-symmetric) `RingProperty`**, there is no
`P_<m> R_<n>` — you go through `P_<m>.left R_<n>` (`toPred R_<n>`) and
`P_<m>.right R_<n>` (`toPred R_<n>ᵐᵒᵖ`), **one theorem each**, each named for
its own side and verdict, matching what DART actually recorded for
`has_on_left`/`has_on_right` on this specific ring (check
its `properties.yaml`, not just the property's own left/right stance — they can
differ per ring, that's the whole reason this split exists). Follow
`DartLean/Slop/Rings/R_15/P_80.lean`:

```lean
/-- `PROP_000<m>` for `RING_000<n>`, **left**: <why>. -/
@[dart_ring_property]
theorem not_P_<m>_left_R_<n> : ¬ P_<m>.left R_<n> := by
  dsimp [P_<m>, R_<n>]
  <proof of the left cell>

/-- `PROP_000<m>` for `RING_000<n>`, **right**: <why>. -/
@[dart_ring_property]
theorem P_<m>_right_R_<n> : P_<m>.right R_<n> := by
  <proof of the right cell>
```

Where the two sides really are the same argument — a commutative ring, or an
anti-automorphism `R ≃+* Rᵐᵒᵖ` — prove the left one for real and derive the
right one from it by name (`RingProperty.left_iff_right_of_isMulCommutative`,
or the ring's own `left_iff_right`); don't repeat the work.

If one side resists — often the harder or `false` side needs a genuine
ad hoc construction (an explicit ideal, module map, etc.) that's out of
scope to build from scratch — leave *that side's theorem* `sorry`, **without**
`@[dart_ring_property]` (which rejects `sorry`), with a docstring explaining what's missing, and still prove the
other side for real. That is exactly why the sides are separate theorems: the
`sorry` no longer costs you the side you did prove.

Add `public import DartLean.Slop.Rings.R_<n>.Properties` (or `.P_<m>`) to `DartLean.lean`
if it isn't there yet.

## 5. Build

Build the files you changed with `lake build <Module.Name>` (e.g. `lake build DartLean.Slop.Rings.R_<n>.Properties`) and resolve any errors before considering this done. No `sorry`s.
