# dart-lean

Lean 4 formalization of ring-theory examples from the [Database of Ring
Theory](https://github.com/rschwiebert/dart_data) (DART), on top of
Mathlib/TauCeti. **This repo is dedicated to the actual Lean formalization only**
— defining rings/properties in Lean and proving which rings satisfy which
properties.

## Status

- All ring properties (but P_62), meta-properties, theorems, ring relations, ring definitions, and ring
  properties from DART have been formalized in this repo. If you need
  theory about something not in mathlib, it may already be given for that
  definition in this repo. Check before re-developing it from scratch.
- We have also added many `T_10nnnn` theorems that are new to this repository.
  We also have filled in almost all ring meta-properties and many ring-property
  pairs that are not in DART.

## Layout of this repo

- `DartLean/RingProperty.lean` — the `RingProperty` structure: bundles a
  predicate on rings with a proof that it's invariant under ring
  isomorphism (`well_defined`). Every formalized DART property is an
  instance of this.
- `DartLean/RingProperties/P_<n>/Def.lean` — defines `P_<n> : RingProperty`
  for DART's `PROP_<n>`, e.g. `P_8 := ⟨IsDomain, ...⟩` for `PROP_000008`
  ("domain").
- `DartLean/RingProperties/P_<n>/Meta.lean` - defines theorems `MP_<n>_P_<m>`
  formalizing the nth metaproperty (`DartLean/RingMetaProperty.lean`) for `P_<m>`;
  `MetaRefutations.lean` beside it proves the refutations `not_MP_<n>_P_<m> : ¬ MP_<n> P_<m>`
- `DartLean/Rings/R_<n>/`:
  - `Def.lean` — defines `R_<n>` as a concrete type for DART's `RING_<n>` plus basic instances.
  - `Subsets.lean` - defines subsets of the ring, e.g. jacobson radical, units, idempotents, socle, singular ideals
  - `Dimension.lean` - defines dimensions of the ring, e.g. cardinality, krull dimension, (weak) global dimension
  - `Properties.lean` and `P_<m>.lean` - - proves `P_<m> R_<n>` (that ring `R_<n>` satisfies property `P_<m>`), matching a `has_on_left`/`has_on_right` fact in DART's data. Larger proofs get their own `P_<m>.lean`, smaller proofs are bundled into a single Properties.lean
- `DartLean/RingTheorems/T_<n>.lean` - Prove theorem <n>, or equivalently
  `LOG_<n>` in the database.
  - Note that while most theorems in DART are of the forms "properties X and Y imply/iff properties Z and W", the rule engine can also state facts about subsets or dimensions as well, e.g. "field implies krull dimension = 0".
  - For theorems specific to dart-lean, they are numbered 100000+n and contain a directory `T_10nnnn/` that contains one (or more) LOG*.yaml and maybe CITE/PUB*.yamls as well.
- `DartLean/Slop/RingRelations/` has `RR_<n>.lean` files for ring relations, including some 100000+n relations local to this project.
- `DartLean.lean` imports every file
- `site/` has a single-page web app displaying the formalization.

## New AI-generated work goes in `DartLean/Slop/`

Changes should not be made to the top-level directory without explicit authorization,
unless it is something trivial like changing the name of a Slop import.
**Any new ring, ring-property, ring theorem formalization written
by an AI session goes in the mirrored `DartLean/Slop/Rings/R_<n>/` /
`DartLean/Slop/RingProperties/P_<n>/Def.lean` or `DartLean/Slop/RingTheorems` instead**.
If you are proving new properties of a ring that is not in slop, the properties should go in slop,
e.g. for a ring in `DartLean/Rings/R_<n>` the property gets put in `DartLean/Slop/Rings/R_<n>/P_<m>.lean`

The user manually reviews and moves (`mv`) files out of `Slop` into the
top-level directory so a given ring/property/theorem **Always check both**
before assuming something isn't formalized yet.

## Formalizing

- Don't worry about compile times. You shouldn't increase `max_heartbeats`
  but dont waste time checking build times unless there's a good reason.
- We are trying to check the accuracy of the upstream database. If you
  require any additional hypotheses when formalizing then this is important
  to surface, EXCEPT for adding Nontrivial in a ring theorem. DaRT assumes
  non-trivial rings, our formalization doesn't, so it's possible we need to
  add this assumption in some places.
- Fix build warnings and do not add `set_option`s.
- A parameter/dimension/subset on a parameterized ring (R_<n> prm) is a claim
  about every Param value.

## Side-code convention (DART left/right ↦ `.left`/`.right`)

A DART rule's numeric side code maps **directly** onto `RingProperty.left`/`.right`: side `2`
("on the left") ↦ `.left`, side `3` ("on the right") ↦ `.right` — never mirrored, regardless of
which reading a given `P_<n>` happens to use as its `toPred`. This holds because `.right` is
*defined* as `toPred Rᵐᵒᵖ`, so unfolding it always reproduces DART's own right-handed wording
(e.g. `P_63.right R = IsArtinianRing Rᵐᵒᵖ` is literally "right Artinian").

Rule symmetry (symmetric / sym). symmetric: false means the rule engine applies both the written rule and its opposite-ring mirror,
swapping side codes 2 and 3 in every hypothesis and conclusion. symmetric: true tells the engine to use only the written orientation.

## Orchestrating parallel subagents

When running multiple subagents in parallel (e.g. formalizing several
`T_<n>`/`P_<n>`/`R_<n>` in one batch), do not busy-poll for their completion
(no `sleep`-then-check loops). Just wait until all agents
in the batch have finished; each completion arrives as a task notification.
Only do consolidated work (wiring imports, running the authoritative
`lake build`, launching the next batch) once every agent in the current
batch has reported back.

## Closure

`lake exe export_results --closure` takes all exported properties/meta-properties and computes
the closure of all inferred properties/meta-properties. Many (meta-)properties that
are not stated in Lean are still inferred.

## API

A significant amount of API has been developed for this project that does not
exist in mathlib. Search it with `rg` over `DartLean/ and TauCeti (`.lake/packages/TauCeti/`).
Prefer Mathlib > `MathlibPRs` > TauCeti. Our `P_n`/`R_n` definitions should only use Mathlib,
we prove equivalences to the TauCeti definitions in `DartLean/Slop/TauCetiBridge/` or just next
to our definition.
