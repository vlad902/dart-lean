"""DaRT's rule syntax: `ring_deduced`/`ring_subset_deduced`/`ring_dim_deduced` atoms, side codes, and
subset/dimension values in a normal form shared by DaRT's strings and the closure's Lean values.

Used by `compare_dart.py`, `pr_review.py` and `lib/closure_rules.py`.
"""

from __future__ import annotations

import re


# DART `ring_deduced` side codes, see `DartRuleSide` in `DartLean/Attributes.lean`.
SIDE_CODES = {"unspecified": 0, "left_and_right": 1, "left": 2, "right": 3, "left_or_right": 4}


def num(name: str) -> int:
    """`DartLean.R_12` / `DartLean.MP_3` / `PROP_000012` -> 12."""
    return int(re.search(r"(\d+)$", name).group(1))



QUOTED = r'"((?:[^"\\]|\\.)*)"'
PROP_RE = re.compile(r'ring_deduced\("(has|lacks)",(\d),(\d+)\)')
SUBSET_RE = re.compile(r'ring_subset_deduced\((?:' + QUOTED + r'|(\w+)),(\d+)\)')
DIM_RE = re.compile(r'ring_dim_deduced\((?:' + QUOTED + r'|(\w+)),(\d),(\d+)\)')


def unescape(v: str) -> str:
    """A Souffle string literal's contents, unescaped (`LOG_000482` writes `$\\{0\\}$`)."""
    return re.sub(r'\\([\\"])', r'\1', v)


def parse_clause(s: str):
    """A DART `hyps`/`concs` string as a list of atoms `(mode, side, what)`, where `what` is a
    property number, `("subset", id, value)`, `("dimension", id, value)`, or, for a subset or
    dimension whose value is a variable, `("var", (kind, id), name)`. Values are normalized
    (`fact_value`)."""
    atoms = []
    for part in (p.strip() for p in s.split(" AND ")):
        if m := PROP_RE.fullmatch(part):
            atoms.append((m.group(1), int(m.group(2)), int(m.group(3))))
        elif m := SUBSET_RE.fullmatch(part):
            if m.group(2):
                atoms.append(("has", 0, ("var", ("subset", int(m.group(3))), m.group(2))))
                continue
            atoms.append(("has", 0, ("subset", int(m.group(3)),
                                     fact_value("subset", unescape(m.group(1)), dart=True))))
        elif m := DIM_RE.fullmatch(part):
            side, k = int(m.group(3)), int(m.group(4))
            if m.group(2):
                atoms.append(("has", side, ("var", ("dimension", k), m.group(2))))
            else:
                atoms.append(("has", side, ("dimension", k,
                                            fact_value("dimension", unescape(m.group(1)), dart=True,
                                                       dim_id=k))))
        else:
            return None
    return atoms


def pair_variables(h, c):
    """Folds DART's `ring_dim_deduced(X, side, k)` hypothesis and `ring_dim_deduced(X, side, k')`
    conclusion (or the `ring_subset_deduced` pair) into one conclusion atom `("dimeq", {k, k'})`
    (`"subeq"`), the shape `@[dart_ring_theorem]` records; several conclusions about `X` give one
    such atom each. None if the variables aren't paired that way."""
    hv = [a for a in h if isinstance(a[2], tuple) and a[2][0] == "var"]
    cv = [a for a in c if isinstance(a[2], tuple) and a[2][0] == "var"]
    if not hv and not cv:
        return h, c
    if len(hv) != 1 or not cv:
        return None
    eqs = []
    for v in cv:
        # side 0 (a symmetric dimension, or a subset) pairs with either side
        if 0 not in (hv[0][1], v[1]) and hv[0][1] != v[1] or \
                hv[0][2][2] != v[2][2] or hv[0][2][1][0] != v[2][1][0]:
            return None
        kind = hv[0][2][1][0]
        eqs.append(("has", hv[0][1] or v[1], ("subeq" if kind == "subset" else "dimeq",
                                              frozenset({hv[0][2][1][1], v[2][1][1]}))))
    return [a for a in h if a not in hv], [a for a in c if a not in cv] + eqs


# ---------------------------------------------------------------------------------------------
# Value normalization for subsets and dimensions. Anything not recognized is "uncomparable".

def norm_dart_subset(s: str):
    s = re.sub(r"\s+", "", s.strip("$ "))
    return {r"\{0\}": "ZERO", "R": "ALL", r"\{0,1\}": "{0,1}", r"\{-1,1\}": "{-1,1}",
            r"R\setminus\{0\}": "NONZERO"}.get(s)


def norm_lean_subset(s: str):
    s = re.sub(r"\s+", "", s)
    return {"{0}": "ZERO", "⊥": "ZERO", "⊤": "ALL", "Set.univ": "ALL", "{0,1}": "{0,1}",
            "{1,0}": "{0,1}", "{-1,1}": "{-1,1}", "{1,-1}": "{-1,1}", "{x|x≠0}": "NONZERO",
            "Set.univ\\{0}": "NONZERO", "{0}ᶜ": "NONZERO"}.get(s)


# Dimensions whose `⊤` means "undefined" rather than "infinite": the Loewy length (`DIM_000007`) is
# an ordinal when the Loewy series reaches R and is undefined otherwise; `⊤` is that case, written
# `undefined` on the DaRT side so it is not read as an infinite ordinal length.
UNDEFINED_TOP_DIMS = {7}


def norm_dart_dim(s: str, dim_id=None):
    s = s.strip("$ ").replace(",", "").replace(" ", "")
    if dim_id in UNDEFINED_TOP_DIMS and s == "undefined":
        return "UNDEF"
    if re.fullmatch(r"\d+", s):
        return int(s)
    return {r"\infty": "INF", r"\aleph_0": "ALEPH0", r"\mathfrakc": "CONT",
            r"\mathfrak{c}": "CONT", r"2^{\aleph_0}": "CONT"}.get(s)


def norm_lean_dim(s: str, dim_id=None):
    s = s.replace(" ", "")
    if dim_id in UNDEFINED_TOP_DIMS and s == "⊤":
        return "UNDEF"
    while s.startswith("↑"):
        s = s[1:]
    if re.fullmatch(r"\(\d+\)|\d+", s):
        return int(s.strip("()"))
    return {"⊤": "INF", "Cardinal.aleph0": "ALEPH0", "ℵ₀": "ALEPH0",
            "Cardinal.continuum": "CONT", "𝔠": "CONT", "2^ℵ₀": "CONT"}.get(s)


def fact_value(kind: str, v: str, dart: bool = False, dim_id=None) -> str:
    """A subset/dimension value in normal form when recognized, else tagged with its source, so
    that two raw values compare equal only when they're the same string from the same side."""
    norm = {("subset", True): norm_dart_subset, ("subset", False): norm_lean_subset,
            ("dimension", True): norm_dart_dim, ("dimension", False): norm_lean_dim}[kind, dart]
    n = norm(v, dim_id) if kind == "dimension" else norm(v)
    if n is not None:
        return str(n)
    return f"{'dart' if dart else 'lean'}:{v}"


# DART's one-sided subsets come in left/right pairs of ids: the singular ideal and the socle.
SUBSET_MIRROR = {5: 6, 6: 5, 7: 8, 8: 7}


def lean_atom(a):
    """An exported `@[dart_ring_theorem]` atom in `parse_clause`'s form."""
    side = SIDE_CODES[a["side"]]
    kind = a.get("kind", "property")
    if kind == "property":
        return (a["mode"], side, num(a["prop"]))
    if "equals_id" in a:
        return (a["mode"], 0 if kind == "subset" else side,
                ("subeq" if kind == "subset" else "dimeq", frozenset({a["id"], a["equals_id"]})))
    return (a["mode"], 0 if kind == "subset" else side, (kind, a["id"], fact_value(kind, a["value"], dim_id=a["id"])))


def mirror_atom(a):
    mode, side, what = a
    side = {2: 3, 3: 2}.get(side, side)
    if isinstance(what, tuple) and what[0] == "subset":
        what = ("subset", SUBSET_MIRROR.get(what[1], what[1]), what[2])
    if isinstance(what, tuple) and what[0] == "subeq":
        what = ("subeq", frozenset(SUBSET_MIRROR.get(k, k) for k in what[1]))
    return (mode, side, what)


_SIDE_TEXT = {0: "", 1: " on the left and right", 2: " on the left", 3: " on the right",
              4: " on the left or right"}
_RAW_ATOM = re.compile(r"\s*(ring_deduced|ring_subset_deduced|ring_dim_deduced)\((.*)\)\s*$")


def rule_readable(d: dict, prop_names: dict, subset_names: dict, dim_names: dict) -> str:
    """The `readable` text of the rule row `d` (its `hyps`, `concs` and `variety`), worded as DaRT
    words its own rows: "ring is [not ]<property>[ on <side>]", "has <subset> <value>",
    "has <dimension> <value>[ on <side>]", joined by `AND` and `===>`/`<==>`. Names are DaRT's,
    by number. Reproduces every DaRT row's `readable` exactly."""
    def atom(a):
        kind, rest = _RAW_ATOM.match(a).groups()
        xs = [x.strip() for x in re.findall(r'"[^"]*"|[^,]+', rest)]
        unq = lambda x: x[1:-1] if x.startswith('"') else x
        if kind == "ring_deduced":
            mode, side, p = unq(xs[0]), int(xs[1]), int(xs[2])
            return f"ring is {'not ' if mode == 'lacks' else ''}{prop_names[p]}{_SIDE_TEXT[side]}"
        if kind == "ring_subset_deduced":
            return f"has {subset_names[int(xs[1])]} {unq(xs[0])}"
        return f"has {dim_names[int(xs[2])]} {unq(xs[0])}{_SIDE_TEXT[int(xs[1])]}"

    def clause(s):
        return " AND ".join(atom(a) for a in s.split(" AND "))
    return f"{clause(d['hyps'])} {'<==>' if d['variety'] == 1 else '===>'} {clause(d['concs'])}"
