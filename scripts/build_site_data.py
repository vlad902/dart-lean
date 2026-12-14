#!/usr/bin/env python3
"""Build site/data.json, the data behind the static viewer in site/, from closure.json and DaRT.

Usage:
    lake exe export_results --closure > closure.json
    python3 scripts/build_site_data.py [--closure PATH] [--dart-data PATH] [--repo PATH] [--out PATH]

Defaults: closure.json in the repo root, DaRT's data from the dart_data submodule, this checkout's
HEAD for the GitHub source links, output site/data.json.

Output layout (compact, everything keyed by DaRT number as a string):
    meta:   {commit, date, github, dart_url, dart_data_commit}
    files:  [path, ...]                      -- source files, referenced by index
    subsets / dimensions / metaprops: {n: name}
    symmetric_dimensions: [n, ...]         -- dimension IDs with the same value on both sides
    props:  {n: {name, sym, comm, src, mps: {mp: cell}}}   -- comm: defined only for commutative rings
    rings:  {n: {name, src, comm, family, props: {p: [left, right] | cell},
                 subsets: {n: cell}, dims: {n: [left, right]}}}
    theorems: [[id, is_iff, hyps, concl, origin, cites], ...] with each hypothesis/conclusion an
              atom [kind ("p"|"s"|"d"), n, side ("" | "l" | "r" | "lr" | "l|r"), negated, rhs?]
              where rhs (subsets/dimensions only) is a value string or the id of another
              subset/dimension it equals; cites = [[pub_key, location], ...]
    pubs:   {pub_key: {authors, year, title, venue, doi, url}}
    rels:   {"RR_<n>": [type, first, second, first_side, second_side, origin]}: "first <type> second",
            e.g. ["SUBRING_OF", "6", "101", "fixed", "fixed", origin] for "R_6 is a subring of R_101";
            a side is "fixed" (a single ring), "family" (every member, at the same parameter)
            or "member" (one member of the family)
    prov:   why the closure decides each fact, from closure.json's `closure.provenance`:
            atoms[a]   property number (int), or a subset/dimension value statement
                       {k: "s"|"d", ids: [id about R, id about Rᵐᵒᵖ] (null: none), v: value, eq,
                       op: stated about Rᵐᵒᵖ (then ids = [its id, null]),
                       base: the subset's id, when op and its id is null}
            local[ring][j]  atom len(atoms) + j at that ring: a value statement about the ring's
                       own members (`jacobson R = ↑m`), in the same form, read on the left only
            rules[g]   rule name ("T_40", "symm.P_1", "excl_3_26", "local.R_216": a ring's copies
                       of its local values, ...)
            schemas[i] clause of rule schemaRule[i], each literal atom*4 + right*2 + positive
            links[i]   [src ring, dst ring, kind, value, relation index]; relations[j] = "RR_<n>"
            why[ring]  flat [atom*2 + right, value, step, ...]: step -1 = input fact,
                       i >= 0 = schemas[i] at this ring, -2 - i = links[i] (for this atom/side)

Theorem citations come from DaRT's LOG_<n> for T_<n>, and from the LOG*.yaml / CITE*.yaml /
PUB*.yaml files in the dart-lean theorem directory T_<n>/ for the repo-local T_1nnnnn rules.

A cell is [holds_or_value, origin, upstream, extra?]:
    origin   = [file_idx, line] when directly proved in Lean, 0 when derived by the closure
    upstream = 1 when DaRT records a value for this cell, 0 otherwise
    extra    = closure reason (metaproperties only): {side, rel, has, lacks} (refuted along a
               relation), {via, lemma} (refuted: implies metaproperty `via`, which fails) or
               {implied, lemma} (holds: implied by the metaproperties `implied`)
A missing cell (null) means Lean decides nothing.
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from pathlib import Path

import yaml


LOADER = getattr(yaml, "CSafeLoader", yaml.SafeLoader)
REPO = Path(__file__).resolve().parent.parent


def num(name: str) -> str:
    return str(int(re.search(r"(\d+)$", name).group(1)))


def load(path: Path):
    if not path.exists():
        return None
    with path.open() as f:
        return yaml.load(f, Loader=LOADER)


class Files:
    def __init__(self):
        self.idx: dict[str, int] = {}
        self.list: list[str] = []

    def origin(self, e: dict):
        f = e["file"]
        if f not in self.idx:
            self.idx[f] = len(self.list)
            self.list.append(f)
        return [self.idx[f], e["line"]]


def show_value(v: str, kind: str, dim_id=None) -> str:
    """A subset (`kind` "s") or dimension ("d") value as the site shows it. The closure's own value
    statements are printed without the `Cardinal` notation (`Cardinal.aleph0`, `Cardinal.mk X`)
    while stated facts use it (`ℵ₀`, `#X`); one form makes the page consistent and lets a fact be
    matched to its cell. Lattice values read as ring theory does: a subset `⊤`/`Set.univ` is R, an
    ideal `⊥` is (0), a dimension `⊤` is ∞, except the Loewy length (`DIM_000007`), whose `⊤` is
    "undefined" (the Loewy series never reaches R)."""
    v = re.sub(r"\bCardinal\.aleph0\b", "ℵ₀", v)
    v = re.sub(r"\bCardinal\.continuum\b", "𝔠", v)
    v = re.sub(r"\bCardinal\.mk ", "#", v)
    if kind == "d":
        if v == "⊤":
            return "undefined" if str(dim_id) == "7" else "∞"
        return v
    v = re.sub(r"\bSet\.univ\b", "R", v)
    return {"⊤": "R", "⊥": "(0)"}.get(v, v)


def provenance(P: dict) -> dict:
    """The compact form of `closure.provenance` described in the module docstring."""
    def atom(a):
        if isinstance(a, str):
            return int(num(a))
        # the DaRT id each side reads as (`dart`: read on the left, on the right), as [id about R,
        # id about Rᵐᵒᵖ]; a statement about Rᵐᵒᵖ has only the first
        k = a["dart"][0]["kind"][0]
        ids = [rd and rd["id"] for rd in a["dart"]]
        v = show_value(a["value"], k, ids[0] or ids[-1])
        if a["eq"]:  # the other side of an equation between two heads, by its DaRT id
            rhs = a["dart_rhs"][0]
            v = {"head": rhs["kind"][0] + str(rhs["id"])} if rhs else v
        out = {"k": k, "ids": ids, "v": v, "eq": a["eq"]}
        if a["about_op"]:
            out["op"] = True
        return out

    rules = [re.sub(r"^DartClosure\.(rule\.)?", "", r["name"]).replace("DartLean.", "") for r in P["rules"]]
    schemas, schema_rule = [], []
    for g, r in enumerate(P["rules"]):
        for sch in r["schemas"]:
            schemas.append([a * 4 + rt * 2 + pos for a, rt, pos in sch])
            schema_rule.append(g)
    soff = [0]
    for r in P["rules"]:
        soff.append(soff[-1] + len(r["schemas"]))
    ring_num = [num(n) for n in P["rings"]]
    links, loff = [], [0]
    for j, r in enumerate(P["relations"]):
        for src, dst, kind, val in r["links"]:
            links.append([ring_num[src], ring_num[dst], kind, val, j])
        loff.append(len(links))
    # a ring's copies of its local values: rule `local.R_<n>`, schemas after the rules' ones
    roff = []
    for r in P["ring_rules"]:
        roff.append(len(schemas))
        rules.append(f"local.R_{num(r['ring'])}")
        for sch in r["schemas"]:
            schemas.append([a * 4 + rt * 2 + pos for a, rt, pos in sch])
            schema_rule.append(len(rules) - 1)
    # local atom j of a ring is atom len(atoms) + j there; the DaRT id of a subset head, for a
    # statement about Rᵐᵒᵖ that is no DaRT cell
    head_id = {a["head"]: a["dart"]["id"] for L in P["local_atoms"] for a in L["atoms"]
               if not a["op"] and a["dart"]}

    def local_atom(a):
        rd = a["dart"]
        k = rd["kind"][0] if rd else "s"
        out = {"k": k, "v": show_value(a["value"], k, rd and rd["id"]), "eq": False}
        if k == "d":
            out["ids"] = [rd["id"], rd["id"]]
            if a["op"]:
                out["op"] = True
        elif rd:
            out["ids"] = [rd["id"], None]
        else:
            out.update(ids=[None, None], op=True, base=head_id[a["head"]])
        return out

    local = {ring_num[L["ring"]]: [local_atom(a) for a in L["atoms"]] for L in P["local_atoms"]}
    why = {}
    for ring, a, rt, val, kind, g, *i in P["facts"] + P["local_facts"]:
        step = (-1 if kind == "u" else soff[g] + i[0] if kind == "s" else roff[g] + i[0]
                if kind == "r" else -2 - (loff[g] + i[0]))
        why.setdefault(ring_num[ring], []).extend([a * 2 + rt, val, step])
    return {"atoms": [atom(a) for a in P["atoms"]], "local": local, "rules": rules,
            "schemas": schemas, "schemaRule": schema_rule, "links": links,
            "relations": [r["name"].split(".")[-1] for r in P["relations"]], "why": why}


def known(v) -> bool:
    return v is not None and v != ""


def build(closure: dict, dart: Path, repo: Path) -> dict:
    ra = dart / "db" / "ringapp"
    files = Files()

    commit = subprocess.check_output(["git", "-C", str(repo), "rev-parse", "HEAD"], text=True).strip()
    date = subprocess.check_output(
        ["git", "-C", str(repo), "show", "-s", "--format=%cI", "HEAD"], text=True).strip()

    subsets = {num(p.stem): load(p)["name"] for p in sorted((ra / "subset").glob("*.yaml"))}
    dimension_data = {num(p.stem): load(p) for p in sorted((ra / "dimension").glob("*.yaml"))}
    dimensions = {n: d["name"] for n, d in dimension_data.items()}
    symmetric_dimensions = [n for n, d in dimension_data.items() if d["symmetric"]]
    metaprops = {num(p.stem): load(p)["name"] for p in sorted((ra / "metaproperty").glob("*.yaml"))}

    # ---- properties -------------------------------------------------------
    props = {}
    # a property whose definition includes commutativity gets the closure rule `comm.P_<n>`
    comm = {num(r["name"]) for r in closure["closure"]["provenance"]["rules"]
            if r["name"].startswith("DartClosure.comm.")}
    for p in closure["properties"]:
        n = num(p["name"])
        data = load(ra / "property" / f"PROP_{int(n):06d}" / "data.yaml") or {}
        props[n] = {"name": data.get("name", ""), "sym": p["symmetric"], "comm": n in comm,
                    "src": files.origin(p), "mps": {}}

    for n, prop in props.items():
        up = load(ra / "property" / f"PROP_{int(n):06d}" / "metaproperties.yaml") or {}
        prop["_up"] = {num(k): known(v.get("has_metaproperty")) for k, v in up.items()}

    for m in sorted(closure["metaproperties"], key=lambda m: m["source"] != "direct"):
        p, mp = num(m["prop"]), num(m["metaprop"])
        prop = props[p]
        if mp in prop["mps"]:
            continue  # keep the direct proof if there is one
        cell = [1 if m["holds"] else 0,
                files.origin(m) if m["source"] == "direct" else 0,
                1 if prop["_up"].get(mp) else 0]
        if m["source"] == "closure":
            r = m["reason"]
            if "relation" in r:
                cell.append({"side": r["side"], "rel": r["relation"].split(".")[-1],
                             "has": num(r["has"]), "lacks": num(r["lacks"])})
            elif "implied_by" in r:  # holds: the metaproperties `implied_by` imply it
                cell.append({"implied": [str(k) for k in r["implied_by"]],
                             "lemma": r["lemma"].split(".")[-1]})
            else:
                cell.append({"via": num(r["via"]), "lemma": r["lemma"].split(".")[-1]})
        prop["mps"][mp] = cell
    for prop in props.values():
        del prop["_up"]

    # ---- rings ------------------------------------------------------------
    rings = {}
    for r in closure["rings"]:
        n = num(r["name"])
        rdir = ra / "ring" / f"RING_{int(n):06d}"
        data = load(rdir / "data.yaml") or {}
        rings[n] = {"name": data.get("name", ""), "src": files.origin(r),
                    "comm": r["commutative"], "family": r["family"], "dart": rdir.exists(),
                    "props": {}, "subsets": {}, "dims": {},
                    "_up_props": load(rdir / "properties.yaml") or {},
                    "_up_subsets": load(rdir / "subsets.yaml") or {},
                    "_up_dims": load(rdir / "dimensions.yaml") or {}}

    def up_prop(ring, p, side, holds):
        # DaRT records nothing for a commutative-only property on a noncommutative ring: its
        # convention is that the ring lacks it, so such a failure is not new relative to DaRT.
        if ring["dart"] and not ring["comm"] and props[p]["comm"] and not holds:
            return 1
        e = ring["_up_props"].get(f"PROP_{int(p):06d}")
        if not e:
            return 0
        if side == "left":
            return 1 if known(e.get("has_on_left")) else 0
        if side == "right":
            return 1 if known(e.get("has_on_right")) else 0
        return 1 if known(e.get("has_on_left")) or known(e.get("has_on_right")) else 0

    for e in sorted(closure["ring_properties"], key=lambda e: e["source"] != "direct"):
        ring, p = rings[num(e["ring"])], num(e["prop"])
        sym = props[p]["sym"]
        cell = lambda side: [1 if e["holds"] else 0,
                             files.origin(e) if e["source"] == "direct" else 0,
                             up_prop(ring, p, side, e["holds"])]
        if sym:
            ring["props"].setdefault(p, cell("both"))
        else:
            slot = ring["props"].setdefault(p, [None, None])
            sides = [0, 1] if e["side"] == "unspecified" else [0 if e["side"] == "left" else 1]
            for i in sides:
                if slot[i] is None:
                    slot[i] = cell("left" if i == 0 else "right")

    for e in sorted(closure["ring_facts"], key=lambda e: e["source"] != "direct"):
        ring, i = rings[num(e["ring"])], str(e["id"])
        origin = files.origin(e) if e["source"] == "direct" else 0
        if e["kind"] == "subset":
            if i in ring["subsets"]:
                continue
            u = ring["_up_subsets"].get(f"SUBSET_{int(i):06d}") or {}
            ring["subsets"][i] = [show_value(e["value"], "s"), origin, 1 if known(u.get("subset")) else 0]
        else:
            slot = ring["dims"].setdefault(i, [None, None])
            k = 1 if e["op"] else 0
            if slot[k] is not None:
                continue
            u = ring["_up_dims"].get(f"DIM_{int(i):06d}") or {}
            uv = u.get("right_dimension" if k else "left_dimension")
            slot[k] = [show_value(e["value"], "d", i), origin, 1 if known(uv) else 0]

    for ring in rings.values():
        for k in ("_up_props", "_up_subsets", "_up_dims"):
            del ring[k]

    # ---- theorems ---------------------------------------------------------
    SIDE = {"unspecified": "", "left": "l", "right": "r", "left_and_right": "lr",
            "left_or_right": "l|r"}

    def atom(a):
        out = [a["kind"][0], int(num(a["prop"])) if a["kind"] == "property" else a["id"],
               SIDE[a["side"]], 1 if a["mode"] == "lacks" else 0]
        if a["kind"] != "property":
            out.append(show_value(a["value"], a["kind"][0], a.get("id")) if "value" in a
                       else a["equals_id"])
        return out

    def tid(name):
        return [int(x) for x in re.findall(r"\d+", name.split(".")[-1])]

    pubs = {}

    def pub(key: str, path: Path):
        if key not in pubs:
            p = load(path) or {}
            clean = lambda x: re.sub(r"\\(.)", r"\1", str(x or "")).replace("--", "–").strip()
            venue = clean(p.get("journal") or p.get("book_title") or p.get("publisher"))
            if p.get("volume"):
                venue += f" {p['volume']}" + (f"({p['number']})" if p.get("number") else "")
            if p.get("pages"):
                venue += f", {clean(p['pages'])}"
            pubs[key] = {"authors": clean(p.get("authors")), "year": p.get("year") or "",
                         "title": clean(p.get("title")), "venue": venue.strip(", "),
                         "doi": p.get("doi") or "", "url": p.get("url") or ""}
        return key

    local_dirs = {d.name: d for d in (repo / "DartLean").rglob("T_*") if d.is_dir()}

    def cites(name: str):
        m = re.fullmatch(r"T_(\d+)(?:_(\d+))?", name)
        n, k = int(m.group(1)), m.group(2)
        if n < 100000:
            log, cite_dir = load(ra / "logic" / f"LOG_{n:06d}.yaml"), ra / "citation"
        else:
            d = local_dirs.get(f"T_{n}")
            if d is None:
                return []
            log, cite_dir = load(d / (f"LOG_{k}.yaml" if k else "LOG.yaml")), d
        out = []
        for c in (log or {}).get("citation") or []:
            cite = load(cite_dir / f"{c}.yaml") or {}
            p = cite.get("publication") or ""
            if re.fullmatch(r"PUB_\d{6}", p):
                key = pub(p, dart / "db" / "publications" / "publication" / f"{p}.yaml")
            elif p:
                key = pub(f"T_{n}/{p}", cite_dir / f"{p}.yaml")
            else:
                continue
            out.append([key, str(cite.get("location") or "")])
        return out

    theorems = []
    for t in sorted(closure["ring_theorems"], key=lambda t: tid(t["name"])):
        name = t["name"].split(".")[-1]
        theorems.append([name, 1 if t["is_iff"] else 0,
                         [atom(a) for a in t["hyps"]], [atom(a) for a in t["concl"]],
                         files.origin(t), cites(name)])

    rels = {r["name"].split(".")[-1]: [r["relation_type"], num(r["first"]), num(r["second"]),
                                        r["first_side"], r["second_side"], files.origin(r)]
            for r in closure["ring_relations"]}

    dart_commit = subprocess.check_output(["git", "-C", str(dart), "rev-parse", "HEAD"], text=True).strip()

    return {
        "meta": {"commit": commit, "date": date,
                 "github": "https://github.com/vlad902/dart-lean",
                 "dart_url": "https://ringtheory.herokuapp.com",
                 "dart_data_commit": dart_commit},
        "files": files.list,
        "subsets": subsets, "dimensions": dimensions, "metaprops": metaprops,
        "symmetric_dimensions": symmetric_dimensions,
        "props": props, "rings": rings, "theorems": theorems, "pubs": pubs, "rels": rels,
        "prov": provenance(closure["closure"]["provenance"]),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--closure", default=str(REPO / "closure.json"))
    ap.add_argument("--dart-data", default=str(REPO / "dart_data"))
    ap.add_argument("--repo", default=str(REPO))
    ap.add_argument("--out", default=str(REPO / "site" / "data.json"))
    a = ap.parse_args()
    with open(a.closure) as f:
        closure = json.load(f)
    out = build(closure, Path(a.dart_data), Path(a.repo))
    with open(a.out, "w") as f:
        json.dump(out, f, ensure_ascii=False, separators=(",", ":"))


if __name__ == "__main__":
    main()
