"""Unit propagation over the verified closure's clauses (`closure.json`'s `closure.provenance`):
checks whether a DaRT rule follows from the formalization's rule base.

`RuleBase(lean)` loads the clauses (each from a transitively sorry-free `@[dart_*]` theorem, or a
structural one: symmetry, exclusions, value distinctness) and the closure's ring table;
`check_log(LOG row)` returns SUBSUMED / REFUTED / VACUOUS / UNKNOWN / NOT CHECKED with a detail.
Used by `pr_review.py`.
"""

from __future__ import annotations

import re

from lib.dart_atoms import fact_value, num, pair_variables, parse_clause

class RuleBase:
    def __init__(self, lean):
        p = lean["closure"]["provenance"]
        self.atom = {num(a): i for i, a in enumerate(p["atoms"])
                     if isinstance(a, str) and re.search(r"\.P_\d+$", a)}
        self.symmetric = {num(q["name"]) for q in lean["properties"] if q.get("symmetric")}
        # value statements `head R = v`, by the DaRT cell each states when read on the left or the
        # right of a ring (`dart`): (kind, id, value) -> [(atom, right, dimension side)]
        self.vals = {}
        for i, a in enumerate(p["atoms"]):
            if not isinstance(a, dict) or a["eq"]:
                continue
            for right, rd in enumerate(a["dart"]):
                if rd:
                    key = (rd["kind"], rd["id"], fact_value(rd["kind"], a["value"], dim_id=rd["id"]))
                    self.vals.setdefault(key, []).append((i, bool(right), rd.get("side")))
        self.rules = [r["name"].removeprefix("DartClosure.") for r in p["rules"]]
        self.clauses = []  # (rule index, [(var, positive)]), var = (atom, right)
        for g, r in enumerate(p["rules"]):
            for s in r["schemas"]:  # repeated literals count once (`stepSchema`'s "up to repeats")
                self.clauses.append((g, list(dict.fromkeys(((a, bool(rt)), bool(pos)) for a, rt, pos in s))))
        self.empty = {g for g, lits in self.clauses if not lits}
        self.thm_set = {g for g, n in enumerate(self.rules) if n.startswith("rule.")}
        self.watch = {}
        for ci, (_, lits) in enumerate(self.clauses):
            for v, _ in lits:
                self.watch.setdefault(v, []).append(ci)
        # the closure's ring table: ring -> {var: value}
        self.rings = p["rings"]
        if "inhabited_rings" not in p:
            raise ValueError("Closure export lacks inhabited_rings. Regenerate closure.json with "
                             "lake exe export_results --closure.")
        witnessed = set(p["inhabited_rings"])
        self.table = {}
        for row in p["facts"]:
            if self.rings[row[0]] in witnessed:
                self.table.setdefault(row[0], {})[(row[1], bool(row[2]))] = bool(row[3])

    def propagate(self, units, skip=frozenset()):
        """None if consistent, else the set of rule indices behind the conflict."""
        val, why = {}, {}
        queue = []

        def assign(v, b, reason):
            if v in val:
                return val[v] == b
            val[v], why[v] = b, reason
            queue.append(v)
            return True

        def used(ci_or_lits):
            seen, rules, stack = set(), set(), list(ci_or_lits)
            while stack:
                v = stack.pop()
                if v in seen:
                    continue
                seen.add(v)
                ci = why.get(v)
                if ci is not None:
                    rules.add(self.clauses[ci][0])
                    stack.extend(u for u, _ in self.clauses[ci][1] if u != v)
            return rules

        if unmatched := self.empty.difference(skip):
            return {min(unmatched)}
        for v, b in units:
            if not assign(v, b, None):
                return used([v])
        while queue:
            v = queue.pop()
            for ci in self.watch.get(v, ()):
                g, lits = self.clauses[ci]
                if g in skip:
                    continue
                free, sat = None, False
                for u, pos in lits:
                    if u not in val:
                        if free is not None:
                            free = False
                            break
                        free = (u, pos)
                    elif val[u] == pos:
                        sat = True
                        break
                if sat or free is False:
                    continue
                if free is None:  # every literal false
                    r = used([u for u, _ in lits])
                    r.add(g)
                    return r
                assign(free[0], free[1], ci)
        return None

    def formula(self, mode, side, what):
        """A DART atom as (conj, groups): the conjunction (`conj`) or disjunction of its sides,
        each side a group of equivalent (var, positive) literals, var = (atom, right). A value has
        a literal per closure atom stating it (`{0}` and `⊥`, `head Rᵐᵒᵖ` as `right` or
        `about_op`, as the atom's `dart` readings say); a property side has one. None if the
        closure has no atom for it."""
        pos = mode == "has"
        sides = {0: [False], 2: [False], 3: [True], 1: [False, True], 4: [False, True]}[side]
        if isinstance(what, int):
            groups = [[((self.atom[what], r), pos)] for r in sides]
        else:
            kind, k, v = what
            ats = self.vals.get((kind, k, v), [])
            if kind == "subset":  # a subset's side is part of its id
                groups = [[((i, right), pos) for i, right, _ in ats]]
            else:
                groups = [[((i, right), pos) for i, right, s in ats if s == ("right" if r else "left")]
                          for r in sides]
            if not all(groups):
                return None
        conj = (side != 4) if pos else (side == 4)  # lacks(1) = ¬L ∨ ¬R, lacks(4) = ¬L ∧ ¬R
        return conj or len(groups) == 1, groups

    def check(self, hyps, concs, skip=frozenset()):
        """(verdict, detail) for hyps ⟹ concs (atoms in parse_clause form)."""
        cases = [[]]  # hypotheses as cases, lists of groups (an "or" hypothesis splits)
        goals = []  # each goal: groups of which one must hold
        for conj, groups in map(lambda a: self.formula(*a), hyps):
            cases = [c + groups for c in cases] if conj else [c + [g] for c in cases for g in groups]
        for conj, groups in map(lambda a: self.formula(*a), concs):
            goals += [[g] for g in groups] if conj else [groups]
        units = lambda gs, b=True: [(v, p == b) for g in gs for v, p in g]
        # refutation by a ring of the closure's table (its facts hold for every member of a family)
        for ri, facts in self.table.items():
            for c in cases:
                if all(any(facts.get(v) == b for v, b in g) for g in c):
                    for gl in goals:
                        if all(any(facts.get(v) == (not b) for v, b in g) for g in gl):
                            return "REFUTED", f"{self.rings[ri]} satisfies the hypotheses and fails a conclusion"
        live = [units(c) for c in cases if self.propagate(units(c), skip) is None]
        if not live:
            return "VACUOUS", "hypotheses contradictory under the rule base"

        def proves(sk):
            rules = set()
            for c in live:
                for gl in goals:
                    r = self.propagate(c + units(gl, False), sk)
                    if r is None:
                        return None
                    rules |= r
            return rules

        rules = proves(skip)
        if rules is None:
            return "UNKNOWN", ""
        # shrink to a minimal set of theorems (structural clauses always allowed)
        keep = {g for g in rules if g in self.thm_set}
        sk = set(skip) | (self.thm_set - keep)
        for g in sorted(keep):
            if proves(frozenset(sk | {g})) is not None:
                sk.add(g)
                keep.discard(g)
        names = sorted({self.rules[g] for g in keep},
                       key=lambda s: [int(x) if x.isdigit() else x for x in re.split(r"(\d+)", s)])
        return "SUBSUMED", "via " + (", ".join(n.removeprefix("rule.DartLean.") for n in names) or
                                     "structural clauses only")

    def check_log(self, d, skip=frozenset()):
        h, c = parse_clause(d["hyps"]), parse_clause(d["concs"])
        paired = None if h is None or c is None else pair_variables(h, c)
        if paired is None:
            return "NOT CHECKED", "can't parse"
        h, c = paired
        for a in h + c:
            w = a[2]
            if isinstance(w, int) and w not in self.atom:
                return "NOT CHECKED", f"P_{w} has no closure atom"
            if isinstance(w, int) and a[1] == 0 and w not in self.symmetric:
                return "NOT CHECKED", f"side 0 on non-symmetric P_{w} (DART's engine never matches it)"
            if not isinstance(w, int) and w[0] in ("subeq", "dimeq"):
                return "NOT CHECKED", "an equation between subsets/dimensions"
            if not isinstance(w, int) and self.formula(*a) is None:
                return "NOT CHECKED", f"no closure atom for {w[0]} {w[1]} = {w[2]}"
        res = [self.check(h, c, skip)]
        if d.get("variety") == 1:
            res.append(self.check(c, h, skip))
        order = ["REFUTED", "UNKNOWN", "VACUOUS", "SUBSUMED"]
        v, detail = min(res, key=lambda x: order.index(x[0]))
        if v == "SUBSUMED" and len(res) == 2:
            detail = "; ".join(f"{dirn}: {x[1]}" for dirn, x in zip(("⟹", "⟸"), res))
        inert = sorted({f"P_{a[2]}" for a in h + c if a[1] != 0 and a[2] in self.symmetric})
        if inert:  # DART stores a symmetric property's cells on side 0 only
            detail += ("; " if detail else "") + f"note: sided atom on symmetric {', '.join(inert)} " \
                "never matches DART's side-0 cells"
        return v, detail
