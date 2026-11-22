---
name: dart-data-pr-review
description: "Use when reviewing a pull request (or local changes) against DaRT's data repo, rschwiebert/dart_data, by checking it against this formalization. Trigger on \"review dart_data PR #<n>\", a github.com/rschwiebert/dart_data/pull/<n> link, or \"review my dart_data changes\"."
---

# Reviewing a dart_data PR

Review only: report findings, edit nothing (no Lean, no `docs/`, no `dart_data` submodule).

## 1. Setup

- `lake exe export_results --closure > closure.json` if `DartLean/` changed since the last run
  (`pr_review.py` notes newer `.lean` files). A stale closure adds the same noise to base and head.
  Note that building the project to export closure may take over an hour and requires over 30GB of
  disk space. The latest `closure.json` is [mirrored online](https://vlad902.github.io/dart-lean/closure.json),
  you can check the git revision [here](https://vlad902.github.io/dart-lean/data.json). That
  includes the commit that closure.json was built from to avoid needless re-builds.
- PR metadata and diff, no `gh auth` needed:
  ```
  curl -sL https://api.github.com/repos/rschwiebert/dart_data/pulls/<N>
  curl -sL https://patch-diff.githubusercontent.com/raw/rschwiebert/dart_data/pull/<N>.diff
  ```
- Skip `map_dotfiles/`, `static/img/ring_maps/`, `db/moduleapp/`: not formalized here.

## 2. Run

```
python3 scripts/pr_review.py <N>              # PR: merge base vs head, fetched as tarballs
python3 scripts/pr_review.py <BASE> <HEAD>    # two local dart_data trees (or their db/ringapp)
```

About 10 s. Exit status 1 iff the PR adds a `❌` entry. See the script's docstring for the sections.

## 3. Interpret

| Output | Meaning / action |
|---|---|
| `+` under a `❌` section | PR value disagrees with Lean. Open the cited Lean declaration (file:line in the line) and decide which side is wrong; give the evidence. |
| `-` under a `❌` section | PR resolves a known disagreement. Report it. |
| `+` missing theorem / ring / relation / meta-property | New upstream entry with no Lean counterpart. Report as follow-up Lean work. For a relation, grep `DartLean/Slop/RingRelations/` for both ring ids. |
| cells count drops | PR fills cells Lean already decides; agreements (disagreements are `❌` lines). |
| LOG rule `SUBSUMED` | True: follows from sorry-free Lean theorems. Note an exact copy among `DartLean/{,Slop/}RingTheorems/T_1*/LOG*.yaml` (grep the conclusion ids): that `T_1nnnnn` becomes redundant once merged. |
| LOG rule `REFUTED` | False, or the named ring's Lean facts are. Major finding. |
| LOG rule `VACUOUS` | Hypotheses contradictory: the rule never fires. Report. |
| LOG rule `UNKNOWN` / `NOT CHECKED` | Not decided (unit propagation is incomplete; subset/dimension rules aren't checked). Check the citation by hand. |
| `metaprops` `+` dangling | A `has_metaproperty: false` row lost its counterexample; DaRT must hand-edit it (trap 1). |
| `metaprops` `+` contradicted | A `true` row a relation edge refutes. |
| `reasons` `+` | A `lacks` cell propagated from a null (trap 2). |

## 4. Manual checks

- **Ring redefined** (description changed): re-check every input cell against the new definition, the
  ring's edges in `relation/data.yaml`, `dimensions.yaml`, keywords, the description's `href` target.
  Its Lean `Def.lean` no longer matches: follow-up work.
- **Reason-text churn** on unrelated rings (engine re-run: `symmetry with left side` vs full rule text,
  one contrapositive swapped for another): dismiss only after confirming no `has_on_*` value changed
  (trap 3; the closure diff shows value changes, not reason changes).
- **Citations** of new rules and cells: spot-check theorem/page.
- **Hygiene**: null `reason_*` on a non-null cell, citation without a reason, `Logic (rings) ?`
  placeholders.

## 5. Report

Terse, facts only: what the PR gets right (agrees with Lean), what it misses, what it introduces that
is wrong, follow-up Lean work (new rules/rings/relations, redefined rings). End with **Suggested edits
to this skill** if the review hit something it should cover (a new error class, a misleading
instruction, a check worth scripting); otherwise omit that section.

## Reference

| thing | file |
|---|---|
| ring × property | `db/ringapp/ring/RING_*/properties.yaml` |
| property × metaproperty | `db/ringapp/property/PROP_*/metaproperties.yaml` |
| rules | `db/ringapp/logic/LOG_*.yaml`: `hyps`/`concs` are `ring_deduced(mode, side, prop)`; `variety: 1` = iff |
| relations | `db/ringapp/relation/data.yaml`: `first <relation_type> second` |
| metaproperty defs | `db/ringapp/metaproperty/METAPROP_*.yaml`: `relation_type` |
| errata | `db/ringapp/erratum/`: errors in the cited literature, not in DaRT's data |

- Side codes: `0` unspecified (symmetric), `1` left and right, `2` left, `3` right, `4` left or right.
  `lacks` negates the whole side formula: `lacks` 1 = ¬L ∨ ¬R, `lacks` 4 = ¬L ∧ ¬R.
- `has_on_*: null` is unknown, not false.
- DaRT's engine applies every rule mirrored, so a side-3 rule with `symmetric: false` still yields
  left-side reasons.
- `relationlogic` reasons may cite a ring with no direct edge (transitive closure of the relation).
- Trap 1: `has_metaproperty` is a stored column; DaRT's `propagate_relation` only ever writes `false`
  and never retracts, so correcting a ring cell that was the sole counterexample leaves a stale row.
- Trap 2: DaRT's `process_relations.py` reads `has_on_left: null` as `lacks` for symmetric properties,
  so unknowns spread as falsehoods along relation edges, with a reason citing a null cell.
- Trap 3: PRs often carry unrelated reason-text churn from an engine re-run.
