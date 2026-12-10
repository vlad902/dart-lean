#!/usr/bin/env python3
"""Compare the formalization's exported `@[dart_*]` facts and verified closure against `dart_data`.

Usage:
    lake exe export_results --closure > closure.json
    python3 scripts/compare_dart.py closure.json [--dart-data PATH] [--summary] [--limit N]
        [--skip SUBSTR]

Reads the JSON written by `lake exe export_results --closure` (the `@[dart_*]` declarations,
plus the closure's results) and the upstream YAML
under `dart_data/db/ringapp`, then prints:

* conflicts: a Lean fact whose value disagrees with DART (rings, properties, theorems,
  meta-properties, ring relations, ring/property cells, subsets, dimensions);
* missing: DART entries with no Lean counterpart;
* cells (ring/property, meta-property, subset, dimension) Lean decides that DART leaves blank or
  has no entry for;
* rule atoms (DART's or our LOG rows') with a side code DART's engine never produces, so the rule
  never fires;
* closure findings: meta-property refutations that contradict a tagged meta-property;
* Lean theorems named for a DART rule that doesn't exist or that DART has switched off, and our
  LOG rows marked inactive;
* rule rows whose `readable` text isn't their encoding in DART's wording;
* rules marked `symmetric: true` whose left/right mirror is a different rule no other row states
  (DART's engine then never adds it);
* warnings about DART rules whose encoding should change upstream.

Ring/property cells are compared in two layers. A *direct* Lean fact is a `@[dart_ring_property]`
theorem (`"source": "direct"`). The *closure* is the rest of `ring_properties`
(`"source": "closure"`): every property fact that follows from the
direct facts, theorems, ring relations and meta-properties, each one covered by the kernel-checked
theorem `DartClosure.sound` (the list itself comes from compiled code). A DART cell counts as
missing when the closure doesn't reach it.

Subset and dimension cells are compared the same way, from `ring_facts` (direct
`@[dart_ring_fact]` theorems and values the closure derives), in a normal form
(`lib/dart_atoms.py`'s `norm_dart_*`/`norm_lean_*`) covering the common values (`{0}`, `R`, `{0,1}`, numbers, `∞`, `ℵ₀`,
`𝔠`, ...); any other value only matches the identical string from the same source, and is counted
as not compared.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import sys
from pathlib import Path

import yaml

from lib.dart_atoms import (SUBSET_MIRROR, fact_value, lean_atom, mirror_atom, num, pair_variables,
                             parse_clause, rule_readable)

LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
REPO = Path(__file__).resolve().parent.parent


def dart_value(v):
    """A DaRT subset/dimension value as a string: an unquoted YAML number (`0`, `1`) loads as an
    `int`, which must still be compared, not skipped as falsy or rejected by the normalizers."""
    return None if v is None or v == "" else str(v)


def load_yaml(path: Path):
    with path.open() as f:
        return yaml.load(f, Loader=LOADER)


def theorem_row(name: str) -> tuple[int, int]:
    """`DartLean.T_100248` -> (100248, 1), `DartLean.T_100248_2` -> (100248, 2): the rule in
    `T_<n>/LOG.yaml` (DART's `LOG_<n>` when `n < 100000`) or in `T_<n>/LOG_<k>.yaml`."""
    m = re.search(r"T_(\d+)(?:_(\d+))?$", name)
    return int(m.group(1)), int(m.group(2) or 1)


def log_row(path: Path) -> int:
    """`LOG.yaml` -> 1, `LOG_<k>.yaml` -> k."""
    m = re.fullmatch(r"LOG(?:_(\d+))?", path.stem)
    return int(m.group(1) or 1)


def loc(entry: dict) -> str:
    if "file" not in entry:
        return entry.get("source", "?")
    return f"{entry['file']}:{entry.get('line') or '?'}"


def is_normal(v) -> bool:
    return not (isinstance(v, str) and v.startswith(("dart:", "lean:")))


# ---------------------------------------------------------------------------------------------
# Loading DART


class Dart:
    def __init__(self, root: Path):
        self.root = root
        self.props = {num(p.name): load_yaml(p / "data.yaml") for p in sorted(root.glob("property/PROP_*"))}
        self.metaprops = {}  # (k, n) -> entry
        for p in root.glob("property/PROP_*/metaproperties.yaml"):
            for e in (load_yaml(p) or {}).values():
                self.metaprops[(num(e["metaproperty"]), num(e["property"]))] = e
        self.rings, self.cells, self.subsets, self.dims = {}, {}, {}, {}
        for r in sorted(root.glob("ring/RING_*")):
            n = num(r.name)
            data = load_yaml(r / "data.yaml")
            if (data or {}).get("name") == "recycle":  # id freed upstream, no ring behind it
                continue
            self.rings[n] = data
            if (r / "properties.yaml").exists():
                for e in (load_yaml(r / "properties.yaml") or {}).values():
                    m = num(e["property"])
                    for side in ("left", "right"):
                        # cell -> (value or None, reason)
                        self.cells[(n, m, side)] = (e[f"has_on_{side}"], e[f"reason_{side}"])
            if (r / "subsets.yaml").exists():
                for e in (load_yaml(r / "subsets.yaml") or {}).values():
                    self.subsets[(n, num(e["subset_type"]))] = (dart_value(e["subset"]), e["reason"])
            if (r / "dimensions.yaml").exists():
                for e in (load_yaml(r / "dimensions.yaml") or {}).values():
                    k = num(e["dimension_type"])
                    for side in ("left", "right"):
                        self.dims[(n, k, side)] = (dart_value(e[f"{side}_dimension"]),
                                                   e[f"reason_{side}"])
        self.dim_symmetric = {num(p.stem): bool(load_yaml(p).get("symmetric"))
                              for p in root.glob("dimension/DIM_*.yaml")}
        self.subset_names = {num(p.stem): load_yaml(p)["name"] for p in root.glob("subset/SUBSET_*.yaml")}
        self.dim_names = {num(p.stem): load_yaml(p)["name"] for p in root.glob("dimension/DIM_*.yaml")}
        self.logics = {num(p.stem): load_yaml(p) for p in root.glob("logic/LOG_*.yaml")}
        self.relations = {num(k): v for k, v in (load_yaml(root / "relation" / "data.yaml") or {}).items()}
        # METAPROP_<k>'s relation type, e.g. METAPROP_3 "passes to subrings" is SUBRING_OF.
        self.metaprop_relation = {num(p.stem): load_yaml(p).get("relation_type")
                                  for p in root.glob("metaproperty/METAPROP_*.yaml")}



# ---------------------------------------------------------------------------------------------
# Report


# A section's title starts with ❌ when it reports a disagreement with DART or a closure failure,
# and with ⚠️ when DART has something Lean doesn't or a tagged theorem states more than its LOG row.
SERIOUS, WARNING = "❌", "⚠️"
# Warnings about our own LOG rows rather than about DART; printed after the other warnings.
OWN_LOG_WARNINGS = ("⚠️ tagged Lean theorems stronger than their LOG.yaml",
                    "⚠️ our LOG rows whose readable text doesn't match their encoding",
                    "⚠️ LOG.yaml without a tagged Lean theorem",
                    "⚠️ our LOG rows marked symmetric whose mirror DART's engine wouldn't add")


class Report:
    def __init__(self):
        self.sections: dict[str, list[str]] = collections.OrderedDict()
        self.totals: dict[str, int] = {}  # sections whose header count isn't their line count

    def add(self, section: str, line: str):
        self.sections.setdefault(section, []).append(line)

    def add_total(self, section: str, total: int, lines: list[str] = ()):
        """A section that only reports a count, with optional breakdown lines."""
        self.sections.setdefault(section, []).extend(lines)
        self.totals[section] = total

    def print(self, summary_only: bool, limit: int):
        # serious sections first, then warnings (our-LOG-row warnings last), each in the order
        # it was added
        ordered = sorted(self.sections.items(),
                         key=lambda x: (not x[0].startswith(SERIOUS), not x[0].startswith(WARNING),
                                        x[0] in OWN_LOG_WARNINGS))
        for i, (section, lines) in enumerate(ordered):
            if i and not summary_only:
                print()
            print(f"== {section}: {self.totals.get(section, len(lines))}")
            if not summary_only:
                for line in lines[:limit] if limit else lines:
                    print(f"  {line}")
                if limit and len(lines) > limit:
                    print(f"  ... {len(lines) - limit} more")


def compare(lean, dart: Dart, rep: Report):
    # Rings.
    lean_rings = {num(e["name"]): e for e in lean["rings"]}
    for n, d in sorted(dart.rings.items()):
        e = lean_rings.get(n)
        if e is None:
            rep.add("⚠️ missing rings", f"R_{n}")
        elif e["commutative"] != bool(d.get("is_commutative")):
            rep.add("❌ conflicting rings", f"R_{n}: Lean commutative={e['commutative']}, "
                    f"DART is_commutative={d.get('is_commutative')} ({loc(e)})")

    # Properties.
    lean_props = {num(e["name"]): e for e in lean["properties"]}
    for n, d in sorted(dart.props.items()):
        e = lean_props.get(n)
        if e is None:
            rep.add("⚠️ missing properties", f"P_{n} ({d.get('name')})")
        elif e["symmetric"] != bool(d.get("symmetric")):
            rep.add("❌ conflicting properties", f"P_{n}: Lean symmetric={e['symmetric']}, "
                    f"DART symmetric={d.get('symmetric')} ({loc(e)})")
    sym = {n for n, e in lean_props.items() if e["symmetric"]}
    # A commutative-only property is defined only on commutative rings, so having it implies
    # `commutative` (`P_1`).
    comm_only = {1} | {n for n, d in dart.props.items() if d.get("commutative_only")}

    # Meta-properties.
    lean_mps = {(num(e["metaprop"]), num(e["prop"])): e for e in lean["metaproperties"]}
    for (k, n), d in sorted(dart.metaprops.items()):
        v = d.get("has_metaproperty")
        if v is None:
            continue
        e = lean_mps.get((k, n))
        note = " [DART: commutative_only]" if d.get("commutative_only") else ""
        if e is None:
            rep.add("⚠️ missing meta-properties", f"MP_{k} P_{n}: DART {v}{note}")
        elif e["holds"] != v:
            rep.add("❌ conflicting meta-properties",
                    f"MP_{k} P_{n}: Lean {e['holds']}, DART {v}{note} ({loc(e)})")
    blank = sum(1 for key in lean_mps
                if key in dart.metaprops and dart.metaprops[key].get("has_metaproperty") is None)
    absent = sum(1 for key in lean_mps if key not in dart.metaprops)
    if blank + absent:
        rep.add_total("meta-property cells Lean decides that DART doesn't", blank + absent,
                      [f"{blank} DART leaves blank", f"{absent} DART has no entry for"])

    # Theorems. DART's side code for a symmetric property is immaterial, so it's normalized to 0;
    # a `has` pair on sides 2 and 3 is side 1 and a `lacks` pair is side 4, as
    # `@[dart_ring_theorem]` records them, and a side-2/3 atom beside the side-1 `has` (side-4
    # `lacks`) is redundant. Alongside a `commutative` hypothesis every side code of a `has` atom
    # means the same thing.
    def side_free(p):
        """Whether `p`'s DART side code is immaterial: a symmetric property or dimension."""
        if isinstance(p, tuple):
            return p[0] in ("subset", "subeq", "dimension", "dimeq") and (
                p[0] in ("subset", "subeq") or all(dart.dim_symmetric.get(k) for k in
                                                   (p[1] if p[0] == "dimeq" else (p[1],))))
        return p in sym

    def norm_atoms(atoms, commutative=False):
        atoms = {(mode, 0 if side_free(p) else side, p) for mode, side, p in atoms}
        both = {"has": 1, "lacks": 4}
        for mode, side, p in list(atoms):
            if side == 2 and (mode, 3, p) in atoms:
                atoms -= {(mode, 2, p), (mode, 3, p)}
                atoms.add((mode, both[mode], p))
        atoms -= {(mode, s, p) for mode, side, p in atoms if side == both[mode] for s in (2, 3)}
        if commutative:
            atoms = {(mode, 0 if mode == "has" else side, p) for mode, side, p in atoms}
            # `commutative` beside another commutative-only property is redundant
            if any(mode == "has" and p in comm_only - {1} for mode, side, p in atoms):
                atoms.discard(("has", 0, 1))
        return collections.Counter(atoms)

    def mirror_canon(h, c, iff=False):
        """Rewrites the implication `h → c` to an equivalent form, using that the left/right mirror
        of a rule holds too: with every other atom mirror-invariant, a single `has` hypothesis on
        side 4 ("on the left or right") may as well be on side 2, and with mirror-invariant
        hypotheses, a `has` conclusion on both sides (side 1) may as well be on the left.

        Only `has` atoms: `lacks` on side 4 is `¬L ∧ ¬R` and on side 1 is `¬(L ∧ R)`, which these
        rewrites would change. Nothing is rewritten for an `iff` rule, where they don't preserve
        the converse. An atom is mirror-invariant when `mirror_atom` fixes it, which a one-sided
        subset (ids 5–8, side 0) is not."""
        if iff:
            return collections.Counter(h), collections.Counter(c)
        inv = lambda a: mirror_atom(a) == a
        h, c = collections.Counter(h), collections.Counter(c)
        four = [a for a in h if a[1] == 4 and a[0] == "has"]
        if len(four) == 1 and h[four[0]] == 1 and all(inv(a) for a in list(h) + list(c)):
            h -= collections.Counter(four)
            h[(four[0][0], 2, four[0][2])] += 1
        if all(inv(a) for a in h):
            c = collections.Counter({(m, 2 if s == 1 and m == "has" else s, p): k
                                     for (m, s, p), k in c.items()})
        return h, c

    def implies(a, b):
        """Whether atom a entails atom b (same property, a stronger side)."""
        if a == b:
            return True
        (ma, sa, pa), (mb, sb, pb) = a, b
        # a finite dimension value rules out `∞` (or, for the Loewy length, `undefined`):
        # `f R = 1` entails `f R ≠ ⊤`
        if (ma, mb) == ("has", "lacks") and sa == sb and isinstance(pa, tuple) and \
                isinstance(pb, tuple) and pa[0] == pb[0] == "dimension" and pa[1] == pb[1] and \
                pb[2] in ("INF", "UNDEF") and pa[2].isdigit():
            return True
        weaker = {"has": {1: {2, 3, 4}, 2: {4}, 3: {4}}, "lacks": {4: {1, 2, 3}, 2: {1}, 3: {1}}}
        return pa == pb and ma == mb and sb in weaker[ma].get(sa, set())

    def generalizes(lh, lc, dh, dc):
        """Whether the Lean implication `lh → lc` entails DART's `dh → dc`."""
        return (all(any(implies(d, l) for d in dh) for l in lh)
                and all(any(implies(l, d) for l in lc) for d in dc))

    def match_rule(d, h, c, e, lenient=False):
        """How the Lean theorem `e` compares with the rule `d`, parsed as `h → c`: "same",
        "general" (Lean proves more), "iff" (an `↔` against an implication or the reverse), or
        "differs". With `lenient`, a Lean `↔` matches an implication row in either direction, but
        an `<==>` row still needs a Lean `↔`."""
        is_iff = d["variety"] == 1
        lean_atoms = [lean_atom(a) for a in e["hyps"]], [lean_atom(a) for a in e["concl"]]
        commutative = any(x[0] == "has" and x[2] in comm_only for x in lean_atoms[0] + h)
        both = is_iff or (lenient and e["is_iff"])
        lh, lc = mirror_canon(*(norm_atoms(x, commutative) for x in lean_atoms), iff=both)
        # The left/right mirror of a theorem is equivalent to it (apply it to `Rᵐᵒᵖ`), and DART's
        # `symmetric` flag only says whether its engine also adds the mirror, so it isn't compared.
        same = general = False
        for flip in (lambda a: a, mirror_atom):
            dh, dc = mirror_canon(norm_atoms((flip(a) for a in h), commutative),
                                  norm_atoms((flip(a) for a in c), commutative), iff=both)
            same |= (lh, lc) == (dh, dc) or (both and (lh, lc) == (dc, dh))
            general |= not is_iff and (generalizes(lh, lc, dh, dc) or
                                       (lenient and e["is_iff"] and generalizes(lc, lh, dh, dc)))
        # an `<==>` row needs a Lean `↔`, even when the atoms match
        if lenient and is_iff and not e["is_iff"]:
            return "iff"
        if lenient and same:
            return "same"
        if e["is_iff"] != is_iff and not lenient:
            return "iff"
        return "same" if same else "general" if general else "differs"

    # `T_<n>` (row 1) and `T_<n>_<k>` (row `T_<n>/LOG_<k>.yaml`), keyed by (n, k).
    lean_rows = {theorem_row(e["name"]): e for e in lean["ring_theorems"]}
    lean_thms = {n: e for (n, k), e in lean_rows.items() if k == 1}
    for n, d in sorted(dart.logics.items()):
        if not d.get("active"):
            # DART switched the rule off (often as doubtful); a Lean proof of it is worth a look
            if n in lean_thms:
                rep.add("⚠️ Lean theorems for rules DART has switched off",
                        f"T_{n}: {d.get('readable')} ({loc(lean_thms[n])})")
            continue
        h, c = parse_clause(d["hyps"]), parse_clause(d["concs"])
        paired = None if h is None or c is None else pair_variables(h, c)
        e = lean_thms.get(n)
        if paired is None:
            rep.add("DART rules this script can't parse", f"LOG_{n}: {d['hyps']} / {d['concs']}")
            continue
        h, c = paired
        for clause in (h, c):
            atoms = [(mode, 0 if side_free(p) else side, p) for mode, side, p in clause]
            for a in atoms:
                if a[1] == 2 and ("has", 3, a[2]) in atoms and a[0] == "has":
                    rep.add("DART rule encoding warnings", f"LOG_{n}: has(2,{a[2]}) AND has(3,{a[2]}) "
                            f"should be has(1,{a[2]}) — {d.get('readable')}")
                if any(b != a and implies(b, a) for b in atoms):
                    rep.add("DART rule encoding warnings", f"LOG_{n}: {a[0]}({a[1]},{a[2]}) is "
                            f"redundant, another conjunct implies it — {d.get('readable')}")
        if e is None:
            rep.add("⚠️ missing theorems", f"T_{n}: {d.get('readable')}")
            continue
        res = match_rule(d, h, c, e)
        if res == "iff":
            rep.add("❌ conflicting theorems", f"T_{n}: Lean is_iff={e['is_iff']}, DART "
                    f"variety={d['variety']} — DART: {d.get('readable')} ({loc(e)})")
        elif res == "general":
            rep.add("theorems Lean proves more generally than DART states",
                    f"T_{n}: DART: {d.get('readable')} ({loc(e)})")
        elif res == "differs":
            rep.add("❌ conflicting theorems",
                    f"T_{n}: statement differs — DART: {d.get('readable')} ({loc(e)})")

    # A `T_<n>` below 100000 names DART's `LOG_<n>`, which must exist.
    for n, e in sorted(lean_thms.items()):
        if n < 100000 and n not in dart.logics:
            rep.add("❌ Lean theorems named for a DART rule that doesn't exist",
                    f"T_{n}: DART has no LOG_{n} ({loc(e)})")

    # Our own rules against the DaRT-shaped rows beside them: `T_<n>` states `T_<n>/LOG.yaml` and
    # `T_<n>_<k>` states `T_<n>/LOG_<k>.yaml`. A row with no `T_<n>_<k>` of its own (a converse, a
    # mirror, ...) is checked against every tagged `T_<n>_*`, one of which may state or imply it.
    for (n, k), e in sorted(lean_rows.items()):
        if n < 100000 and k > 1:
            rep.add("our theorems with no LOG row", f"{e['name'].rsplit('.', 1)[-1]}: DART's "
                    f"LOG_{n} has no further rows ({loc(e)})")
    dirs = {n: (REPO / e["file"]).with_suffix("") for (n, k), e in lean_rows.items() if n >= 100000}
    for n, d_dir in sorted(dirs.items()):
        rows = {log_row(p): p for p in d_dir.glob("LOG*.yaml")}
        for (m, k), e in sorted(lean_rows.items()):
            if m == n and k not in rows:
                rep.add("our theorems with no LOG row",
                        f"{e['name'].rsplit('.', 1)[-1]}: no {d_dir.name}/"
                        f"{'LOG.yaml' if k == 1 else f'LOG_{k}.yaml'} ({loc(e)})")
        for k, row in sorted(rows.items()):
            own = lean_rows.get((n, k))
            candidates = [own] if own else [e for (m, _), e in sorted(lean_rows.items()) if m == n]
            if not candidates:
                continue  # reported below, with the other rows no tagged theorem states
            d = load_yaml(row)
            where = f"T_{n}/{row.name}"
            if not d.get("active"):
                rep.add("⚠️ our LOG rows marked inactive", f"{where}: {d.get('readable')}")
            h, c = parse_clause(d["hyps"]), parse_clause(d["concs"])
            paired = None if h is None or c is None else pair_variables(h, c)
            if paired is None:
                rep.add("our LOG rows this script can't parse", f"{where}: {d['hyps']} / {d['concs']}")
                continue
            rank = {"same": 0, "general": 1}
            res, e = min(((match_rule(d, *paired, e, lenient=True), e) for e in candidates),
                         key=lambda x: rank.get(x[0], 2))
            if res == "general":
                rep.add("⚠️ tagged Lean theorems stronger than their LOG.yaml", f"{where}: {d.get('readable')} ({loc(e)})")
            elif res != "same":
                section = ("❌ conflicting theorems (vs our LOG row)" if own is not None
                           else "our extra LOG rows no tagged theorem states")
                rep.add(section, f"{where}: {d.get('readable')} ({loc(e)})")
    for d_dir in sorted(REPO.glob("DartLean/**/T_1[0-9][0-9][0-9][0-9][0-9]")):
        if not d_dir.is_dir():
            continue
        n = num(d_dir.name)
        if n in lean_thms:
            continue
        rows = [r for r in sorted(d_dir.glob("LOG*.yaml"), key=log_row)
                if (n, log_row(r)) not in lean_rows]
        if rows:
            more = f" (+{len(rows) - 1} more rows)" if len(rows) > 1 else ""
            rep.add("⚠️ LOG.yaml without a tagged Lean theorem", f"{rows[0].relative_to(REPO)}{more}")

    # Every rule row, DART's and ours, read as DART's engine reads it.
    dart_rows = [(f"LOG_{n}", d) for n, d in sorted(dart.logics.items()) if d.get("active")]
    own_rows = [(str(p.relative_to(REPO / "DartLean")), load_yaml(p))
                for p in sorted(REPO.glob("DartLean/**/T_1[0-9][0-9][0-9][0-9][0-9]/LOG*.yaml"))]
    own_rows = [(w, d) for w, d in own_rows if d.get("active")]

    # `readable` is the row's encoding in words, as DART words its own rows (`rule_readable`).
    prop_names = {n: d["name"] for n, d in dart.props.items()}
    for rows, section in ((dart_rows, "DART rules whose readable text doesn't match their encoding"),
                          (own_rows, "⚠️ our LOG rows whose readable text doesn't match their encoding")):
        for where, d in rows:
            try:
                want = rule_readable(d, prop_names, dart.subset_names, dart.dim_names)
            except (AttributeError, KeyError, ValueError):
                continue  # an atom this script can't read; reported by the other checks
            if d.get("readable") != want:
                rep.add(section, f"{where}: {d.get('readable')!r}, should be {want!r}")

    # Side codes DART's engine never produces: it writes a non-symmetric property's facts on
    # sides 2 and 3 and a symmetric one's on side 0, so an atom with a non-symmetric property on
    # side 0, or a symmetric one on side 2 or 3, matches nothing and the rule is dead (DART's
    # LOG_587 had `has(0, 80)` until upstream fixed it). Read off the raw side codes: the
    # normalization the comparisons above use would hide it.
    for where, d in dart_rows + own_rows:
        for clause in (d["hyps"], d["concs"]):
            for mode, side, p in parse_clause(clause) or ():
                if isinstance(p, tuple) or p not in lean_props:
                    continue
                if (p in sym and side in (2, 3)) or (p not in sym and side == 0):
                    kind = "symmetric" if p in sym else "non-symmetric"
                    rep.add("❌ rule atoms that can never match",
                            f"{where}: {mode}({side},{p}) — P_{p} is {kind} — {d.get('readable')}")

    # `symmetric: true` tells DART's engine the rule is its own left/right mirror, so it doesn't
    # add the mirror (with `false` it does). That is never wrong, only weaker than it could be,
    # when the mirror is a different rule that no other row states; for our rows the fix is
    # always `symmetric: false`, since every Lean rule holds for every ring, mirrored too.
    def rule_keys(h, c, iff):
        """The rule `h → c` (or `h ↔ c`) in normal form, as the set of its equivalent readings."""
        commutative = any(a[0] == "has" and a[2] in comm_only for a in h) and (
            not iff or any(a[0] == "has" and a[2] in comm_only for a in c))
        if commutative:
            # on a commutative ring the two sides agree, for `lacks` atoms and the one-sided
            # subsets (left/right socle, singular ideal) too
            def flat(a):
                mode, side, p = a
                canon = lambda k: min(k, SUBSET_MIRROR.get(k, k))
                if isinstance(p, tuple) and p[0] == "subset":
                    p = ("subset", canon(p[1]), p[2])
                elif isinstance(p, tuple) and p[0] == "subeq":
                    p = ("subeq", frozenset(map(canon, p[1])))
                return (mode, 0 if not isinstance(p, tuple) else side, p)
            h, c = [flat(a) for a in h], [flat(a) for a in c]
        nh, nc = mirror_canon(norm_atoms(h, commutative), norm_atoms(c, commutative), iff=iff)
        key = (frozenset(nh.items()), frozenset(nc.items()))
        return {key, (key[1], key[0])} if iff else {key}

    def symmetric_check(rows, section):
        parsed = []
        for where, d in rows:
            h, c = parse_clause(d["hyps"]), parse_clause(d["concs"])
            paired = None if h is None or c is None else pair_variables(h, c)
            if paired is None:
                continue
            h, c = paired
            iff = d["variety"] == 1
            own = rule_keys(h, c, iff)
            mirror = rule_keys([mirror_atom(a) for a in h], [mirror_atom(a) for a in c], iff)
            parsed.append((where, d, own, mirror))
        # the rules the engine runs: every row, and the mirror of each `symmetric: false` one
        effective = set()
        for where, d, own, mirror in parsed:
            effective |= own | (set() if d.get("symmetric") else mirror)
        for where, d, own, mirror in parsed:
            if d.get("symmetric") and not (mirror & own) and not (mirror & effective):
                rep.add(section, f"{where}: {d.get('readable')}")

    symmetric_check(dart_rows, "DART rules marked symmetric whose mirror the engine never adds")
    symmetric_check(own_rows, "⚠️ our LOG rows marked symmetric whose mirror DART's engine wouldn't add")

    # Ring relations.
    lean_rels = {num(e["name"]): e for e in lean.get("ring_relations", [])}
    for n, d in sorted(dart.relations.items()):
        e = lean_rels.get(n)
        stmt = f"{d['first']} {d['relation_type']} {d['second']}"
        if e is None:
            rep.add("⚠️ missing ring relations", f"RR_{n}: {stmt}")
        elif (e["relation_type"], num(e["first"]), num(e["second"])) != \
                (d["relation_type"], num(d["first"]), num(d["second"])):
            rep.add("❌ conflicting ring relations", f"RR_{n}: Lean R_{num(e['first'])} "
                    f"{e['relation_type']} R_{num(e['second'])}, DART {stmt} ({loc(e)})")
        elif e["first_side"] == "member":
            # A family on the second side at one member is DART's reading ("a subring of some
            # member"); on the first side it proves the relation for one member, not the family.
            rep.add("⚠️ ring relations Lean proves for only one member of the first ring",
                    f"RR_{n}: {stmt} ({loc(e)})")
    for n in sorted(set(lean_rels) - set(dart.relations)):
        rep.add("ring relations not in DART", f"{lean_rels[n]['name']} ({loc(lean_rels[n])})")

    # Ring/property cells: a direct Lean fact, else the verified closure's value.
    facts = collections.defaultdict(list)  # cell -> every Lean entry deciding it
    for e in lean["ring_properties"]:
        sides = ("left", "right") if e["side"] == "unspecified" else (e["side"],)
        for side in sides:
            facts[(num(e["ring"]), num(e["prop"]), side)].append(e)
    for x in lean["closure"].get("metaproperty_contradictions", []):
        rep.add("❌ closure: meta-property refutations contradicting a tagged meta-property",
                f"{x['metaprop']} {x['prop']}: {json.dumps(x['reason'])}")
    for (n, m, side), (v, reason) in sorted(dart.cells.items()):
        es = facts.get((n, m, side))
        cell = f"R_{n} P_{m} {side}"
        if v is None:
            continue
        if es:
            for holds in sorted({e["holds"] for e in es if e["holds"] != v}):
                # cite a direct fact when there is one, else the verified closure
                e = next((e for e in es if e["holds"] == holds and e.get("source") != "closure"),
                         None)
                where = loc(e) if e else "closure"
                rep.add("❌ conflicting ring properties",
                        f"{cell}: Lean {holds}, DART {v} ({where}) — DART reason: {reason}")
        else:
            rep.add("⚠️ missing ring properties", f"{cell}: DART {v} — {reason}")
    # DART's convention: a noncommutative ring lacks every commutative-only property, without
    # an entry for it.
    def implicit(k):
        n, m, _ = k
        return (m in comm_only - {1} and n in dart.rings
                and not (dart.rings[n] or {}).get("is_commutative")
                and not any(e["holds"] for e in facts[k]))
    undecided = [k for k in facts if k not in dart.cells or dart.cells[k][0] is None]
    conv = sum(1 for k in undecided if implicit(k))
    blank = sum(1 for k in undecided if k in dart.cells and not implicit(k))
    absent = len(undecided) - conv - blank
    if undecided:
        rep.add_total("ring/property cells Lean decides that DART doesn't", len(undecided),
                      [f"{blank} DART leaves blank", f"{absent} DART has no entry for",
                       f"{conv} commutative-only properties failing on noncommutative rings "
                       "(implicitly false in DART)"])

    # Subsets and dimensions: the Lean values of a cell, direct and from the closure. A cell can
    # have several (a ring-specific set and the closure's `⊥`, say); it matches when one of them
    # is DART's value in normal form.
    values = collections.defaultdict(list)  # (ring, kind, id, side) -> [(normal value, entry)]
    for e in lean["ring_facts"]:
        side = "right" if e["kind"] == "dimension" and e["op"] else "left"
        values[(num(e["ring"]), e["kind"], e["id"], side)].append((fact_value(e["kind"], e["value"], dim_id=e["id"]), e))
    uncomparable = 0
    dart_has = {(n, "subset", k, "left") for (n, k), (v, _) in dart.subsets.items() if v}
    dart_has |= {(n, "dimension", k, side) for (n, k, side), (v, _) in dart.dims.items() if v}
    for kind in ("subset", "dimension"):
        undecided = sum(1 for key in values if key[1] == kind and key not in dart_has and not (
            kind == "dimension" and dart.dim_symmetric.get(key[2]) and
            (key[0], kind, key[2], "right" if key[3] == "left" else "left") in dart_has))
        if undecided:
            rep.add_total(f"{kind} cells Lean decides that DART doesn't", undecided)
    cells = [(n, "subset", k, "left", v, reason) for (n, k), (v, reason) in dart.subsets.items()]
    cells += [(n, "dimension", k, side, v, reason) for (n, k, side), (v, reason) in dart.dims.items()]
    for n, kind, k, side, v, reason in sorted(cells, key=lambda x: x[:4]):
        if not v:
            continue
        label = f"R_{n} {'SUBSET' if kind == 'subset' else 'DIM'}_{k}" + \
            ("" if kind == "subset" else f" {side}")
        dv = fact_value(kind, v, dart=True, dim_id=k)
        lvs = values.get((n, kind, k, side), [])
        if not lvs and kind == "dimension" and dart.dim_symmetric.get(k):
            lvs = values.get((n, kind, k, "right" if side == "left" else "left"), [])
        if not lvs:
            rep.add(f"⚠️ missing {kind}s", f"{label}: DART {v}")
            continue
        comparable = [(lv, e) for lv, e in lvs if is_normal(lv) and is_normal(dv)]
        if any(lv == dv for lv, _ in comparable):
            continue
        if not comparable:
            uncomparable += 1
            continue
        lv, e = comparable[0]
        if e.get("source") == "closure":
            rep.add(f"❌ conflicting {kind}s (via closure)", f"{label}: Lean {lv}, DART {v} — {reason}")
        else:
            rep.add(f"❌ conflicting {kind}s (direct Lean fact)",
                    f"{label}: Lean {lv}, DART {v} ({loc(e)}) — {reason}")
    if uncomparable:
        rep.add_total("subset/dimension values not compared (no normal form)", uncomparable)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("closure", help="JSON from `lake exe export_results --closure` ('-' for stdin)")
    ap.add_argument("--dart-data", type=Path, default=REPO / "dart_data" / "db" / "ringapp",
                    help="path to dart_data's db/ringapp (default: the submodule)")
    ap.add_argument("--summary", action="store_true", help="only print section counts")
    ap.add_argument("--limit", type=int, default=0, help="max lines per section (0 = all)")
    ap.add_argument("--skip", action="append", default=[], metavar="SUBSTR",
                    help="omit sections whose title contains SUBSTR (repeatable)")
    if len(sys.argv) == 1:
        ap.print_help()
        return 2
    args = ap.parse_args()

    lean = json.load(sys.stdin if args.closure == "-" else open(args.closure))
    rep = Report()
    compare(lean, Dart(args.dart_data), rep)
    for s in list(rep.sections):
        if any(x in s for x in args.skip):
            del rep.sections[s]
    rep.print(args.summary, args.limit)
    conflicts = any(s.startswith(SERIOUS) for s in rep.sections)
    return 1 if conflicts else 0


if __name__ == "__main__":
    sys.exit(main())
