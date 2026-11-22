---
name: import-mathlib-pr
description: "Use to download a mathlib PR (or multiple PRs) to MathlibPRs/. Trigger on \"import mathlib PR #<n>\" or similar."
---

# Import Mathlib PRs

Mathlib PRs live under `MathlibPRs/`, in particular, all of the files
for PR #NNN live under `MathlibPRs/PRNNN/` with a top-level `MathlibPRs/PRNNN.lean`
that imports all of them.

## 0. Gather context first

Download the mathlib PR information from GitHub. The PR body's "depends on: #NNN" checklist
is the authoritative dependency list — an unchecked item is a real, still-open dependency that
must be downloaded first

If it has dependencies, check if they already exist in
`MathlibPRs/`. All dependencies should be downloaded *FIRST* before downloading a PR depending
on them. Note that closed dependencies (e.g. "Merged by Bors") have already landed in mathlib
so they do not need to be downloaded.

If a PR (e.g. a dependent PR) is marked WIP that should be called out to the user to check if
they intend to try to download a WIP PR. `large-import` PRs are fine.

## 1. Download and set-up new PR

Download the PR diff, e.g. by using the URL
`https://patch-diff.githubusercontent.com/raw/leanprover-community/mathlib4/pull/NNN.diff`

We want to re-create the file/directory structure of Mathlib under `MathlibPRs/PRNNN/`.
So if the PR modifies `Mathlib/ABC/DEF.lean` then you should create a `MathlibPRs/PRNNN/ABC/DEF.lean`.
If this is an entirely new file, then you can just download and place it there as is. You may
need to change `import`s to refer to imports in `MathlibPRs` (either for this PR or one it depends on.)

NOTE: If the PR changes `Mathlib.lean`, you can ignore that change. It does not need to be imported.

IMPORTANT NOTE: Some PRs include files/changes from PREVIOUS dependent PRs, these should be not re-copied!
You should only include *new* files/changes. Since each PR's diff is generated against `master`, a file
already covered by an earlier downloaded dependency will show up again as a full "new file" — diff it
against the copy you already have to see what's actually new. If a later PR only *adds* declarations to
a file an earlier PR created, don't re-emit the whole file: put just the new declarations in a new file
under the later PR's own directory, `import` the earlier PR's file for the base content, and reopen
whatever `open`/`universe`/`variable`/`section` context those declarations need (see the outline below).
A single PR can require importing more than one earlier sibling PR this way — check what identifiers the
new declarations actually reference, not just the new file's own `import` line, to get the full list.

If the PR only changes part of a file, you will need to copy the imports from the original file as well as
any `variable` blocks and `namespace`s so that the changes you copied have the correct context and will
compile correctly. You may need to look at PRs it depends on to figure out what 'local context' it is
missing if a build fails to build.

For example, a basic outline you may want to start with is:
```lean
module

@[expose] public section

namespace ORIGINALNAMESPACE -- If one exists

variable ... -- If necessary

end ORIGINALNAMESPACE
```

Note that there may be nested sections in the original file, so you will need to figure out which section
a change lives in and what `variable` blocks/`namespace` it requires. These PRs may be based on a different
version of mathlib than what we are pinned to.

After creating any file, build it and ensure it succeeds with NO build failures/sorrys. A `sorry` is not
acceptable here. If it fails to build,
you will need to figure out why and fix it. You can change proof bodies (e.g. if lemma names have changed
upstream) but do not change lemma names/hypotheses/conclusions!

It is possible that adding `set_option backward.isDefEq.respectTransparency false in` to a lemma name on
build failure may help to resolve a build failure or a timeout. This disables new lean language features
that were not implemented at the time some PRs were written that restores the original behavior.

## 2. Create `MathlibPRs/PRNNN.lean`

This file should simply import every file in `MathlibPRs/PRNNN`, i.e.

```lean
module

public import MathlibPRs.PRNNN.ABC.DEF
public import MathlibPRs.PRNNN.ABC.DEF2
```

## 3. Test

Try building `MathlibPRs/PRNNN.lean` and ensure it succeeds, there should be NO sorrys.
Then wire it into `DartLean.lean`
