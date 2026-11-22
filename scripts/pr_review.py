#!/usr/bin/env python3
"""Review a dart_data change against the formalization: what a PR changes, not the whole database.

Usage:
    lake exe export_results --closure > closure.json
    python3 scripts/pr_review.py <PR number>            # fetches the PR's merge base and head
    python3 scripts/pr_review.py <BASE> <HEAD>          # two local dart_data trees
    options: --closure PATH (default closure.json), --limit N (lines per section, 0 = all),
             --all-rules (check every active LOG rule of HEAD, each without its own T_<n>)

<BASE>/<HEAD> are directories: a dart_data checkout (uncommitted edits included) or its
`db/ringapp`. A PR number is resolved through the GitHub API to its head commit and the merge base
with its base branch (what GitHub's "Files changed" diffs against); both trees are downloaded as
codeload tarballs into ~/.cache/dart-lean/pr_review/<sha>/ (only `db/ringapp` is extracted).

Sections:

* closure diff: `compare_dart.compare` run on both trees against the same closure.json; only entries
  that differ are printed: new in HEAD (`+`) or gone from BASE (`-`). A new `❌` entry is a PR value
  that disagrees with Lean; a `-` one is a disagreement the PR resolves. Count-only sections (cells
  Lean decides that DART doesn't) print BASE -> HEAD.
* new LOG rules: every rule added or changed in HEAD, checked against the closure's rule base (the
  clauses `DartClosure.sound` is about, all from transitively sorry-free `@[dart_*]` theorems) by
  unit propagation on a generic ring (`lib/closure_rules.py`):
    SUBSUMED  each conclusion follows (the rules used are listed): the rule is a theorem (for
              nontrivial rings);
    REFUTED   a ring of the closure's table satisfies the hypotheses and provably fails a
              conclusion: the rule is false, or that ring's Lean facts are;
    VACUOUS   the hypotheses are contradictory under the rule base;
    UNKNOWN   none of these. Unit propagation is incomplete: this is not a proof of independence.
  A subset/dimension value is matched to the closure's statements of it by normal form
  (`lib/dart_atoms.fact_value`); rules with an equation between two of them (`LOG_000545`), a value the
  closure doesn't mention, or side 0 on a non-symmetric property are NOT CHECKED.
* metaprops: relation-backed `has_metaproperty: false` rows whose ring-table counterexample is gone
  (DaRT stores the column and never retracts it), and `true` rows a relation edge contradicts.
* reasons: `relationlogic.dl: ... lacks ...` reasons whose cited cell isn't actually false (DaRT's
  `process_relations.py` reads a null cell of a symmetric property as `lacks`).
"""

from __future__ import annotations

import argparse
import io
import json
import os
import re
import sys
import tarfile
import urllib.error
import urllib.request
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from compare_dart import Dart, Report, compare, SERIOUS  # noqa: E402
from lib.closure_rules import RuleBase  # noqa: E402
from lib.dart_atoms import num  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
GH = "rschwiebert/dart_data"
CACHE = Path(os.environ.get("XDG_CACHE_HOME", Path.home() / ".cache")) / "dart-lean" / "pr_review"
UA = {"User-Agent": "dart-lean-pr-review", "Accept": "application/vnd.github+json"}


# ---------------------------------------------------------------------------------------------
# Trees


def get_json(url):
    with urllib.request.urlopen(urllib.request.Request(url, headers=UA)) as r:
        return json.load(r)


def fetch(sha: str) -> Path:
    """`db/ringapp` of commit `sha`, from a codeload tarball (cached)."""
    out = CACHE / sha
    if not (out / "ringapp").is_dir():
        url = f"https://codeload.github.com/{GH}/tar.gz/{sha}"
        with urllib.request.urlopen(urllib.request.Request(url, headers=UA)) as r:
            data = r.read()
        out.mkdir(parents=True, exist_ok=True)
        with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tf:
            members = []
            for m in tf.getmembers():
                parts = m.name.split("/")
                if parts[1:3] == ["db", "ringapp"] and len(parts) > 3:
                    m.name = "/".join(["ringapp"] + parts[3:])
                    members.append(m)
            tf.extractall(out, members=members, filter="data")
    return out / "ringapp"


def pr_trees(n: int) -> tuple[Path, Path]:
    pr = get_json(f"https://api.github.com/repos/{GH}/pulls/{n}")
    head = pr["head"]["sha"]
    base = get_json(f"https://api.github.com/repos/{GH}/compare/{pr['base']['sha']}...{head}")[
        "merge_base_commit"]["sha"]
    print(f"PR #{n} ({pr['state']}): {pr['title']}\n  merge base {base[:10]}, head {head[:10]}")
    return fetch(base), fetch(head)


def ringapp(p: str) -> Path:
    p = Path(p)
    for c in (p / "db" / "ringapp", p):
        if (c / "ring").is_dir() and (c / "property").is_dir():
            return c
    sys.exit(f"{p}: not a dart_data checkout or db/ringapp directory")


def stale_closure(path: Path):
    t = path.stat().st_mtime
    newer = [f for f in (REPO / "DartLean").rglob("*.lean") if f.stat().st_mtime > t]
    if newer:
        print(f"note: {len(newer)} DartLean/*.lean files are newer than {path.name}; rerun "
              f"`lake exe export_results --closure` if they matter (e.g. {newer[0].relative_to(REPO)})")


# ---------------------------------------------------------------------------------------------
# Closure diff


def closure_diff(lean, base: Dart, head: Dart, limit: int):
    reps = []
    for d in (base, head):
        rep = Report()
        compare(lean, d, rep)
        reps.append(rep)
    b, h = reps
    print("\n===== closure diff (+ new in HEAD, - gone from BASE) =====")
    shown = False
    for s in list(dict.fromkeys([*h.sections, *b.sections])):
        if s in b.totals or s in h.totals:
            tb, th = b.totals.get(s, 0), h.totals.get(s, 0)
            if tb != th:
                print(f"== {s}: {tb} -> {th}")
                shown = True
            continue
        bl, hl = b.sections.get(s, []), h.sections.get(s, [])
        bs, hs = set(bl), set(hl)
        lines = [f"+ {x}" for x in hl if x not in bs] + [f"- {x}" for x in bl if x not in hs]
        if not lines:
            continue
        shown = True
        print(f"== {s}: {len(bl)} -> {len(hl)}")
        for x in lines[:limit] if limit else lines:
            print(f"  {x}")
        if limit and len(lines) > limit:
            print(f"  ... {len(lines) - limit} more")
    if not shown:
        print("no differences")
    new_serious = any(s.startswith(SERIOUS) and set(h.sections[s]) - set(b.sections.get(s, []))
                      for s in h.sections)
    return new_serious


def changed_rules(base: Dart, head: Dart):
    key = lambda d: (d.get("hyps"), d.get("concs"), d.get("variety"), d.get("active"))
    return {n: d for n, d in head.logics.items()
            if d.get("active") and (n not in base.logics or key(base.logics[n]) != key(d))}


def rule_section(rb: RuleBase, logics: dict, own_out: bool):
    own = {}  # n -> the groups of T_<n>, T_<n>_<k>
    for g, r in enumerate(rb.rules):
        if m := re.fullmatch(r"rule\.DartLean\.T_(\d+)(_\d+)?", r):
            own.setdefault(int(m.group(1)), set()).add(g)
    for n, d in sorted(logics.items()):
        v, detail = rb.check_log(d, frozenset(own.get(n, ()) if own_out else ()))
        print(f"  LOG_{n} {v}: {d.get('readable')}" + (f"\n      {detail}" if detail else ""))


# ---------------------------------------------------------------------------------------------
# DaRT bookkeeping checks (YAML only)


def mp_issues(d: Dart):
    """(dangling, contradicted) as sets of (PROP, METAPROP) strings."""
    cell = lambda r, p, s: (d.cells.get((r, p, s)) or (None,))[0]
    sup = set()
    for rel in d.relations.values():
        for k, rt in d.metaprop_relation.items():
            if rt != rel["relation_type"]:
                continue
            a, b = num(rel["first"]), num(rel["second"])
            for p in d.props:
                if any(cell(a, p, s) is False and cell(b, p, s) is True for s in ("left", "right")):
                    sup.add((k, p))
    dangling, contra = set(), set()
    for (k, p), e in d.metaprops.items():
        tag = f"PROP_{p:06d} METAPROP_{k:06d}"
        if e.get("has_metaproperty") is False and e.get("relation") is not None and (k, p) not in sup:
            dangling.add(tag)
        if e.get("has_metaproperty") is True and (k, p) in sup:
            contra.add(tag)
    return dangling, contra


REASON = re.compile(r"relationlogic\.dl: ring=(\d+) lacks property=(\d+)"
                    r"(?: on the (left|right))? because ring=(\d+) lacks property=\d+")


def bad_reasons(d: Dart):
    bad = set()
    for (r, p, side), (_, reason) in d.cells.items():
        m = REASON.match(reason or "")
        if not m:
            continue
        src, sp = int(m.group(4)), int(m.group(2))
        v = (d.cells.get((src, sp, side)) or (None,))[0]
        if v is not False:
            bad.add(f"RING_{r:06d} PROP_{sp:06d} {side}: cites RING_{src:06d}, whose cell is {v}"
                    f" (symmetric={d.props.get(sp, {}).get('symmetric')})")
    return bad


def diff_sets(title, b, h):
    print(f"== {title}: {len(b)} -> {len(h)}")
    for x in sorted(h - b):
        print(f"  + {x}")
    for x in sorted(b - h):
        print(f"  - {x}")


# ---------------------------------------------------------------------------------------------


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("trees", nargs="+", help="PR number, or BASE HEAD directories")
    ap.add_argument("--closure", type=Path, default=REPO / "closure.json")
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--all-rules", action="store_true")
    if len(sys.argv) == 1:
        ap.print_help()
        return 2
    args = ap.parse_args()

    if len(args.trees) == 1 and args.trees[0].isdigit():
        try:
            bp, hp = pr_trees(int(args.trees[0]))
        except urllib.error.URLError as e:
            sys.exit(f"PR #{args.trees[0]}: {e}")
    elif len(args.trees) == 2:
        bp, hp = ringapp(args.trees[0]), ringapp(args.trees[1])
    else:
        ap.error("give a PR number or two directories")
    stale_closure(args.closure)
    lean = json.load(open(args.closure))
    base, head = Dart(bp), Dart(hp)

    serious = closure_diff(lean, base, head, args.limit)

    rb = RuleBase(lean)
    logics = head.logics if args.all_rules else changed_rules(base, head)
    print(f"\n===== {'all active' if args.all_rules else 'new or changed'} LOG rules: {len(logics)} =====")
    rule_section(rb, {n: d for n, d in logics.items() if d.get("active")}, own_out=True)

    print("\n===== metaprops =====")
    (bd, bc), (hd, hc) = mp_issues(base), mp_issues(head)
    diff_sets("dangling has_metaproperty: false rows", bd, hd)
    diff_sets("has_metaproperty: true rows a relation edge contradicts", bc, hc)

    print("\n===== reasons =====")
    diff_sets("relationlogic lacks-reasons citing a cell that isn't false", bad_reasons(base), bad_reasons(head))
    return 1 if serious else 0


if __name__ == "__main__":
    sys.exit(main())
