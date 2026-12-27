---
name: new-ring-theorem
description: "Use when adding a new formalized DART ring theorem (a logic-rule implication/equivalence between ring properties) to this repo. Trigger on \"formalize/add (ring) theorem T_<n>\", \"formalize logic rule LOG_<n>\", or similar."
---

# New Ring Theorem

Scaffold a new `T_<n>` theorem for DART's `LOG_<n>` logic rule at
`DartLean/Slop/RingTheorems/T_<n>.lean` (see below — **new
AI-generated work goes in `Slop`, not the top-level
`DartLean/RingTheorems/`**), matching the pattern already established by
`DartLean/RingTheorems/T_14.lean` and `T_161.lean`.

A DART "logic rule" is an implication or equivalence between ring
properties (`ring is X ===> ring is Y`, or `ring is X <==> ring is Y and
Z`) — this repo's `T_<n>` theorems formalize those as `P_<a> R → P_<b> R` (or
`↔`) statements over an already-defined `RingProperty`.

## -1. Check if the theorem is already written to disk

If `DartLean/RingTheorems/T_<n>.lean` or `DartLean/Slop/RingTheorems/T_<n>.lean` already
exists, look at it first.

## 0. Gather context first

- Get the DART id (`n`) for the logic rule (`LOG_<n>`).
- Check **both** `DartLean/RingTheorems/T_<n>.lean` (reviewed) and
  `DartLean/Slop/RingTheorems/T_<n>.lean` (not yet reviewed) for whether this
  theorem already exists — the user manually moves files from the latter
  to the former as they're cleaned up, so either location is live.
- Look up the raw rule in the `dart_data` submodule (zero-pad `n` to 6 digits for the id):

  ```
  cat dart_data/db/ringapp/logic/LOG_000161.yaml
  ```

  - Ring rules only: this repo doesn't yet have a `Modules` formalization, so module rules
    (`dart_data/db/moduleapp/logic/`) are out of scope; stop and flag it to the user.
  - `active` must be `true` (and `readable` shouldn't say
    `[inactive]`) — inactive rules aren't asserted by DART and shouldn't
    be formalized.
  - `hyps`/`concs` are `AND`-joined clauses `ring_deduced("has"|"lacks", side, m)` naming
    `PROP_<m>` (`P_<m>` in this repo's naming); subsets and dimensions use
    `ring_subset_deduced(value, k)` and `ring_dim_deduced(value, side, k)`. Several clauses mean a
    conjunction of *distinct* properties (`P_<a> R ∧ P_<b> R`). Sidedness is the `side` argument
    of a *single* clause: `0` non-chiral, `1` left and right, `2` left, `3` right, `4` left or
    right. Cross-check against the `readable` sentence, and if a rule needs a left/right-specific variant
    of a property that this repo's `P_<m>` doesn't distinguish (it's
    usually the two-sided version), flag that to the user rather than
    guessing at a new predicate.

## 0b. Resolve DART's citation — always, and before writing any proof

**Never inherit an attribution from an existing docstring, a note, or your own
recollection. Resolve the chain yourself and cite only what you actually read.**

```bash
cd dart_data/db
cat ringapp/logic/LOG_<padded-n>.yaml            # -> citation: [CITE_xxxxxx]
cat ringapp/citation/CITE_<xxxxxx>.yaml          # -> location: "Thm 2.8 pp 258-259", publication: PUB_yyyyyy
cat publications/publication/PUB_<yyyyyy>.yaml   # -> authors, title, journal, year
```

Then find the paper, open it at the `location` DART gives, and check that
the statement there really is this rule — hypotheses included. Grep its extracted text
and read around the hit; never `Read` a PDF directly. Some papers are OCR'd scans, so when a statement matters
verbatim confirm it by rendering the page (`pdftoppm -png -r 130 -f N -l N`) and
reading the PNG.

Why this is a hard rule: wrong citations have been found in this repo before, more often than in
DART, including ones that asserted the *opposite* of what the cited paper says.

Two more things the chain tells you:

- `citation: []` means DART asserts the rule with **no reference at all** (e.g.
  `LOG_000054`). That is worth recording in the theorem's docstring: there is no source to check
  the statement against, so any attribution in the repo is the formalizer's own guess.
- The `location` field is often vague (`'?'`, `"mentioned in first paragraphs"`). Read
  around it rather than assuming the theorem number, and if you cannot find the
  paper, say so and request it instead of substituting a source you do have.

If what the reference proves differs from DART's rule — extra hypotheses, a narrower
side, a stronger conclusion — **that discrepancy is a first-class result of this
project**, more valuable than a forced proof. Record it in the theorem's docstring and surface it
to the user. Cross-check candidate counterexamples against DART's own ring table
(`ringapp/ring/RING_*/properties.yaml`), which is a free local refutation oracle; note
that a cell whose `reason_left`/`reason_right` names a `Logic <n>` was *derived* from
that rule and is not independent evidence for it.

## 1. Determine the statement shape

- `variety == 0` (raw `readable` uses `===>`) → implication:
  `P_<h> R → P_<c> R`.
- `variety == 1` (raw `readable` uses `<==>`) → equivalence:
  `P_<h> R ↔ P_<c> R`.
- If `hyps` has multiple ids, conjoin them on the left
  (`P_<a> R ∧ P_<b> R → ...`); same for multiple `concs` ids on the right.
  Existing theorems only exhibit multi-id `concs` (`T_301`); treat
  multi-id `hyps` symmetrically if it comes up.

## 2. Create `DartLean/Slop/RingTheorems/T_<n>.lean`

Template, based on `DartLean/RingTheorems/T_161.lean`:

```lean
module

public import DartLean.RingProperties.P_<h>.Def  -- or the Slop path if P_<h> hasn't been promoted out yet
public import DartLean.RingProperties.P_<c>.Def
-- public import <any extra Mathlib file the proof needs, e.g. Mathlib.RingTheory.SimpleModule.WedderburnArtin>

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_<n> : P_<h> R → P_<c> R := by
  dsimp [P_<h>, P_<c>]
  <proof>

end DartLean
```

`@[dart_ring_theorem]` checks that the statement is a `ring_deduced`-shaped implication or
equivalence over the ring variable (`∀ {R} [Ring R], hyps → concl`, optionally with
`[Nontrivial R]`), that every property in it is `@[dart_property]`-tagged, and that the proof
is sorry-free; it records the rule for export.

Rules dart-lean adds that DaRT doesn't have (`T_<100000+n>`, with a `T_<100000+n>/LOG.yaml`
beside them) get the tag too: every `@[dart_ring_theorem]` takes part in `lake exe export_results --closure`.
A further row `T_<n>/LOG_<k>.yaml` (`k ≥ 2`) that `T_<n>` doesn't already imply gets its own tagged
theorem `T_<n>_<k>` stating exactly that row; mirrors and helpers take other names
(`T_<n>_<k>_mirror`, `T_<n>_<k>_right`). `scripts/compare_dart.py` checks `T_<n>` against
`LOG.yaml`, `T_<n>_<k>` against `LOG_<k>.yaml`, and any untagged row against `T_<n>`. Keep the hypotheses in the
statement (`P R → Q R`), not as binders (`(h : P R) : Q R`), which the attribute rejects. A rule
about a variable value (`Ring.socle R = s ↔ …` for every `s`) can't be tagged.

In `CITE*.yaml`/`PUB*.yaml`, quote free text (`location`, `title`, …), since an unquoted `: ` is invalid YAML;
in double quotes, write `\` as `\\`.

A `ring_subset_deduced(v, k)` / `ring_dim_deduced(v, side, k)` atom is an equation with the head
`@[dart_ring_fact]` uses for that DART id (`dartFactSpecs` in `DartLean/Attributes.lean`), applied
to `R` (left) or `Rᵐᵒᵖ` (right): `Ring.jacobson R = ⊥`, `Ring.socle Rᵐᵒᵖ = ⊤`,
`globalDimension R = 1`, `ringClassicalKrullDim R = 0` (not Mathlib's `ringKrullDim`, which needs
`[CommRing R]`). A variable value, `ring_dim_deduced(X, side, k)` in the hypotheses and
`ring_dim_deduced(X, side, k')` in the conclusion, is an equation between the two heads
(`T_545 : P_5 R → Module.length R R = udim R R`).

For an equivalence (`variety == 1`), use `P_<h> R ↔ P_<c> R` and prove both
directions (see `T_301`'s `refine ⟨fun h ↦ ?_, fun ⟨...⟩ ↦ ?_⟩` pattern for
a worked example unfolding both sides' structures).

**If `P_<h>`/`P_<c>` is a plain (non-symmetric) `RingProperty`** (see the
`new-ring-property` skill), `P_<h> R` doesn't typecheck — write `P_<h>.left R`
or `P_<h>.right R` to prove that property.
You don't need to separately prove a dual 
version here: because the theorem is stated generically for *all* `R`, the
dual fact for any concrete ring `S` falls out for free by instantiating
`T_<n>` at `R := Sᵐᵒᵖ`
do that at the call site (a ring-property proof in `Rings/R_<n>/`), not by
duplicating this theorem. If `P_<h>`/`P_<c>` is a `SymmetricRingProperty`,
`P_<h> R` keeps working unchanged.

If it is symmetric, prefer to use `P_8 R` instead of `P_8.toPred R`.

`dsimp [P_<a>, P_<b>, ...]` unfolds the `RingProperty` wrappers down to
their underlying Mathlib predicates/instances before you prove anything
— start every proof with it.

## 3. Wire it into `DartLean.lean`

Add to the end of `DartLean.lean`:
```lean
import DartLean.Slop.RingTheorems.T_<n>
```

## 4. Build

Build the files you changed with `lake build <Module.Name>` (e.g. `lake build DartLean.Slop.RingTheorems.T_<n>`) and resolve any errors before considering this done. No `sorry`s.
