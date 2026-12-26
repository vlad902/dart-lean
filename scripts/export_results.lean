import Lean.Data.Json
import compute_closure.Elab
import compute_closure.Export
import compute_closure.MetaRefute

/-!
# Exporting the `dart_*`-tagged declarations, and their closure

Usage: `lake exe export_results [--closure] [MODULE...] > results.json`.

Without `--closure`: dumps every `@[dart_*]`-tagged declaration (see `DartLean/Attributes.lean`) as
JSON, analogous to equational_theories's `scripts/export_implications.lean` (in that repository).
With no `MODULE` arguments it imports `DartLean` (the whole project); otherwise exactly the given
modules. Only
declarations reachable from the imported modules show up, since tagging happens as a side effect of
compiling them.

With `--closure` (which always imports all of `DartLean`, plus any given modules, e.g. a downstream
project's): the verified ring-property closure.
Loads `DartLean`, adds the closure's input and the theorem `DartClosure.sound` (see
`scripts/compute_closure/Elab.lean`), with every proof checked by the kernel, then evaluates
`DartLean.Closure.closure DartClosure.input ComputeClosure.fuel`, the term `DartClosure.sound` is
about. `DartClosure.sound` says each property fact it decides holds: for a family `R_n`, that every
member has (or lacks) the property.

The closure output has every field the plain export prints, with each `ring_properties` entry
and `ring_facts` entry marked `"source": "direct"`, followed by an entry `"source": "closure"` (no
declaration, file or line) for each property fact, or subset/dimension value, the closure decides
that no direct entry states. Those values include ring-specific ones: a value that mentions the
ring is a local atom of the closure, copied from a `@[dart_ring_fact]` along the equations between
two subsets or dimensions; a DART cell gets one value (see "Local values" below).
`metaproperties` gets the same marking, plus an entry `"holds": true, "source": "closure"` for
each meta-property the tagged ones give along the implications between meta-properties that no
`@[dart_metaproperty]` declaration states, with its `reason`: the implication lemma and the `k` of
each of its hypotheses `MP_<k>` (`"lemma"`, `"implied_by"`), and an entry `"holds": false,
"source": "closure"` for each meta-property refutation the closure gives that no declaration
states (`scripts/compute_closure/MetaRefute.lean`), with its `reason`: the relation and the two
rings (`"relation"`, `"has"`, `"lacks"`, `"side"`), or the implication lemma and the refuted
meta-property (its conclusion) it comes from (`"lemma"`, `"via"`). The derived meta-properties of
a relation's kind are part of the closure's input, like the tagged ones. A top-level `closure`
field names the theorem, lists the declarations the closure doesn't cover (`skipped`: theorems it
can't read as a rule, relations of a kind it has no `RelKind` for), the stated refutations the
closure gives without them (`redundant_metaproperties`, which can be deleted), any refutation of
a tagged or derived meta-property (`metaproperty_contradictions`), tagged meta-properties the
implications give from the property's other tagged ones (`derivable_metaproperties`: `name`,
`prop`, `metaprop`; per property a largest set that can be deleted together, cycles such as
`MP_1 ⟹ MP_2`, `MP_2 ∧ MP_8 ⟹ MP_1` included), the ring-specific values chosen for DART cells with
their source and the equations copied along (`ring_values`), the other values the closure gives
those cells (`alternative_values`: `ring`, the cell, the chosen `value`, the `other` value, and the
`from`/`via` of each, the other's as the trace derived it), ring-specific `@[dart_ring_fact]`s
derivable from the ring's other values (`derivable_ring_facts`; the copy reaches the
original local atom), and `provenance`: the step that decided each fact (`provenanceJson`), from an
unverified copy of the closure (`scripts/compute_closure/Trace.lean`) that must decide exactly the
same facts.

`derivable_ring_facts` is chosen greedily: each listed fact is derivable from the ring's values
other than itself and the facts listed before it. After deleting several of them, check that the
`--closure` output is unchanged.

What is proved: the kernel checks every input of the closure and `DartClosure.sound`, which uses no
axiom beyond `propext`, `Classical.choice` and `Quot.sound` (checked at each run). Every fact is
about the universe-0 instances `P_m.{0}` and `R_n.{0}`; local values included. What is not
kernel-checked:

* the values printed, computed by compiled code (the closure's evaluation), trusted as far as the
  compiler is;
* the step from an index to the name printed for it. The kernel checks, by `rfl`, that each index of
  `DartClosure.tables` is the ring, property, value statement or local statement whose name the
  output prints for it (`DartClosure.label.*`), but the printing is ordinary code. A value
  statement's label (its subset or dimension, and the value printed) is checked against its
  statement's shape by `ComputeClosure.valueLabelError?`, also ordinary code; a local statement's
  label is checked as it is made (`ComputeClosure.ringLocals`);
* which of a cell's true local values is printed in `ring_facts` (all of them hold), and
  `derivable_ring_facts`, which follows enabled copy edges from the remaining facts to the
  original local atom;
* `provenance`, from an unverified copy of the closure that must decide the same facts.

Each meta-property refutation is a kernel-checked theorem, using only the three axioms above,
whose only premises are lookups into the closure's evaluation (`DartClosure.mpRefute.*`: two, or
three for an `MP_15` one), or a checked implication step (`DartClosure.mpStep.*`). Each derived
meta-property is a kernel-checked theorem using only those axioms (`DartClosure.mpForward.*`: an
implication lemma applied to tagged or derived proofs).

Failures stop the run with an error and no output: a proof the kernel rejects (the error names the
declaration or group item and shows the kernel's message), a value statement whose label check
fails, a rule mentioning a local atom, a meta-property refutation or derived meta-property the
kernel rejects. A
meta-property contradiction (the closure refutes a meta-property a tagged declaration claims) is a
finding about the data, not a failure: the output is still written, each is listed on stderr and in
`closure.metaproperty_contradictions`, and the exit status is 1. With `CLOSURE_DEBUG` set, the
value statements and each failed tactic are printed to stderr.
-/
open Lean DartLean.Closure

private def sideStr (right : Bool) : String := if right then "right" else "left"

/-- The DaRT subset or dimension a value statement with head `head` (stated about `Rᵐᵒᵖ` if
`aboutOp`) states when read on side `right` of a ring, and whether that is about `Rᵐᵒᵖ`: the spec
whose `op` is `aboutOp || right`. None for a statement about `Rᵐᵒᵖ` read on the right (it would be
about `Rᵐᵒᵖᵐᵒᵖ`), or with no spec (a two-sided subset of `Rᵐᵒᵖ`). -/
private def dartReading? (head : Name) (aboutOp right : Bool) :
    Option (DartLean.DartFactSpec × Bool) := do
  guard !(aboutOp && right)
  let op := aboutOp || right
  let spec ← DartLean.dartFactSpecs.find? fun s => s.op == op && s.heads.contains head
  return (spec, op)

/-- A `dartReading?` as JSON: `{"kind": "subset", "id"}` (a subset's side is part of its id) or
`{"kind": "dimension", "id", "side"}`, or `null`. -/
private def readingJson (r : Option (DartLean.DartFactSpec × Bool)) : Json :=
  match r with
  | none => Json.null
  | some (s, op) =>
    if s.isDimension then
      Json.mkObj [("kind", toJson "dimension"), ("id", toJson s.dartId), ("side", toJson (sideStr op))]
    else Json.mkObj [("kind", toJson "subset"), ("id", toJson s.dartId)]

private def relKindStr : RelKind → String
  | .morita => "morita" | .matrix => "matrix" | .subring => "subring" | .image => "image"
  | .corner => "corner" | .fullCorner => "full_corner" | .localization => "localization"
  | .polynomial => "polynomial" | .powerSeries => "power_series" | .completion => "completion"
  | .center => "center"

/-! ### Local values

Which value a DART cell of a ring gets, among the true local atoms on it
(`ComputeClosure.ringLocals`):

* a `@[dart_ring_fact]` stating it always wins;
* otherwise a value statement the closure decides there (the same for every ring);
* otherwise, among the local values the closure derives along copies from the ring's
  ring-specific `@[dart_ring_fact]`s, the one with the fewest copies; ties go to the source
  declaration whose name is first lexicographically, then to the value printed first, then to the
  equations. Copying is followed in rounds by number of copies from the ring's facts, through the
  ring schemas whose premises the closure decides true, and only a cell's chosen value is followed
  further (`saturate`). A DART cell with true local values that this doesn't reach (one only
  reachable through a value that isn't local) takes the one with the fewest copies in the trace
  (`traceBack`), with the same ties.

The other true local atoms on a cell are listed as `alternative_values`; they are closure facts
like any other. -/

open ComputeClosure in
/-- A value reaching a cell: its local atom (none for a value no local atom states), the value
printed, its source, and the copies' equations from it. -/
structure Cand where
  atom : Option Nat
  str : String
  origin : String
  via : Array String := #[]
  deriving Inhabited

/-- The order in which values compete for a cell: fewer copies first, then the source's name, then
the value printed, then the equations. -/
def Cand.before (a b : Cand) : Bool :=
  if a.via.size != b.via.size then a.via.size < b.via.size
  else if a.origin != b.origin then decide (a.origin < b.origin)
  else if a.str != b.str then decide (a.str < b.str)
  else decide (toString a.via < toString b.via)

/-- `Cell`s in a fixed order, to order the cells filled in one round. -/
def cellBefore (a b : ComputeClosure.Cell) : Bool :=
  if a.head != b.head then decide (a.head.toString < b.head.toString) else !a.op && b.op

open ComputeClosure in
/-- The values of ring `n`'s cells: each cell with a value in `starts` keeps the first; the others
get, round by round, the best copy (`Cand.before`) of a value chosen the round before, along
`bySrc` (the copies from each local atom whose premise holds). Returns every cell's value and the
cells filled by copies, in order. -/
def saturate (atoms : Array LocalAtom) (bySrc : Array (Array LocalCopy))
    (starts : Array (Cell × Cand)) : Std.HashMap Cell Cand × Array (Cell × Cand) := Id.run do
  let mut byCell : Std.HashMap Cell Cand := {}
  let mut frontier : Array Cand := #[]
  for (c, F) in starts do
    unless byCell.contains c do
      byCell := byCell.insert c F
      frontier := frontier.push F
  let mut filledAll := #[]
  while !frontier.isEmpty do
    let mut best : Std.HashMap Cell Cand := {}
    for F in frontier do
      let some a := F.atom | continue
      for cp in bySrc[a]! do
        let dc := atoms[cp.dst]!.cell
        if byCell.contains dc then continue
        let G : Cand := { atom := some cp.dst, str := atoms[cp.dst]!.str, origin := F.origin,
                          via := F.via.push cp.label }
        match best[dc]? with
        | some B => if G.before B then best := best.insert dc G
        | none => best := best.insert dc G
    let filled := best.toArray.qsort fun (c, _) (c', _) => cellBefore c c'
    frontier := #[]
    for (c, G) in filled do
      byCell := byCell.insert c G
      filledAll := filledAll.push (c, G)
      frontier := frontier.push G
  return (byCell, filledAll)

open ComputeClosure in
/-- The source declaration and the copies' equations behind true local atom `j` of ring `n`, as
the trace decided it. -/
def traceBack (out : Output) (n : Nat) : Nat → List String → Nat → Option (String × Array String)
  | _, _, 0 => none
  | j, via, fuel + 1 =>
    match out.trace[(⟨n, out.nAtoms + j, false⟩ : PropertyFact)]? with
    | some (true, .unit _) =>
      (out.locals[n]!.starts.find? (·.atom == some j)).map fun sf => (sf.name.toString, via.toArray)
    | some (true, .ringSchema g i) =>
      let (_, c) := out.ringCopies[g]![i]!
      traceBack out n c.src (c.label :: via) fuel
    | _ => none

/-- The local values for the JSON output: `ring_facts` entries, `ring_values`,
`alternative_values`, `derivable_ring_facts`, and counts. -/
structure LocalValues where
  facts : Array Json := #[]
  values : Array Json := #[]
  alternatives : Array Json := #[]
  /-- Ring-specific facts the ring's other values give, chosen greedily (see `localValues`). -/
  derivable : Array Json := #[]
  /-- Ring-specific facts the ring's other values give, each on its own. -/
  alone : Nat := 0
  /-- Cells whose value is chosen by the trace's copy counts, `saturate` reaching none. -/
  fallback : Nat := 0

open ComputeClosure in
/-- Chooses each DART cell's local value (see "Local values" above). -/
def localValues (out : Output) : Except IO.Error LocalValues := do
  let nProps := out.propNames.size
  let some iA := out.propNames.idxOf? `DartLean.P_162
    | throw (IO.userError "P_162 is not a `@[dart_property]`")
  let holds (f : PropertyFact) : Bool := out.state[f]? == some true
  let premiseHolds (n : Nat) : CopyPremise → Bool
    | .atom k r => holds ⟨n, nProps + k, r⟩
    | .always => true
    | .anti => holds ⟨n, iA, false⟩
  let mut copiesOf : Array (Array LocalCopy) := out.ringNames.map fun _ => #[]
  for g in out.ringCopies do
    for (n, c) in g do copiesOf := copiesOf.modify n (·.push c)
  let cellJson (ring : Name) (spec : DartLean.DartFactSpec) : List (String × Json) :=
    [("ring", toJson ring.toString),
     ("kind", toJson (if spec.isDimension then "dimension" else "subset")),
     ("id", toJson spec.dartId),
     ("op", toJson spec.op)]
  let mut res : LocalValues := {}
  for h : n in [0:out.ringNames.size] do
    let ring := out.ringNames[n]
    let L := out.locals[n]!
    let isTrue (j : Nat) : Bool := holds ⟨n, out.nAtoms + j, false⟩
    let mut bySrc : Array (Array LocalCopy) := L.atoms.map fun _ => #[]
    for c in copiesOf[n]! do
      if premiseHolds n c.premise then bySrc := bySrc.modify c.src (·.push c)
    -- the ring's facts, then the closure's values
    let mut starts : Array (Cell × Cand) :=
      L.starts.map fun sf =>
        (sf.cell, { atom := sf.atom, str := sf.str, origin := sf.name.toString })
    for h : k in [0:out.vals.size] do
      let q := out.vals[k]
      for r in [false, true] do
        if q.isEq || (q.aboutOp && r) then continue
        unless holds ⟨n, nProps + k, r⟩ do continue
        let canon := out.uniformCanon[k]!
        let some (c, str) := if r then canon.2 else canon.1 | continue
        starts := starts.push
          (c, { atom := none, str, origin := s!"the closure's {q.head} = {q.value}" })
    let (byCell, filled) := saturate L.atoms bySrc starts
    let mut chosen := byCell
    let mut picks := filled
    -- a DART cell with true local atoms that `saturate` doesn't reach: the fewest copies in the
    -- trace
    let mut late : Std.HashMap Cell Cand := {}
    for h : j in [0:L.atoms.size] do
      let a := L.atoms[j]
      if !isTrue j || byCell.contains a.cell || (specOf? a.cell).isNone then continue
      let some (origin, via) := traceBack out n j [] 100000
        | throw (IO.userError s!"{ring}: no trace for local value {j}")
      let G : Cand := { atom := some j, str := a.str, origin, via }
      match late[a.cell]? with
      | some B => if G.before B then late := late.insert a.cell G
      | none => late := late.insert a.cell G
    for (c, G) in late.toArray.qsort (fun (c, _) (c', _) => cellBefore c c') do
      chosen := chosen.insert c G
      picks := picks.push (c, G)
      res := { res with fallback := res.fallback + 1 }
    for (c, G) in picks do
      let some spec := specOf? c | continue
      let some j := G.atom | continue
      unless isTrue j do
        throw (IO.userError s!"{ring}: the chosen value {G.str} is not decided by the closure")
      res := { res with
        facts := res.facts.push (Json.mkObj (cellJson ring spec ++
          [("value", toJson G.str), ("source", toJson "closure")]))
        values := res.values.push (Json.mkObj (cellJson ring spec ++
          [("value", toJson G.str), ("from", toJson G.origin), ("via", toJson G.via)])) }
    -- the other true local atoms on each DART cell
    let mut listed : Std.HashSet (Cell × String) := {}
    for h : j in [0:L.atoms.size] do
      let a := L.atoms[j]
      unless isTrue j do continue
      let (some spec, some K) := (specOf? a.cell, chosen[a.cell]?) | continue
      if K.str == a.str || listed.contains (a.cell, a.str) then continue
      listed := listed.insert (a.cell, a.str)
      let some (origin, via) := traceBack out n j [] 100000
        | throw (IO.userError s!"{ring}: no trace for local value {j}")
      res := { res with alternatives := res.alternatives.push (Json.mkObj (cellJson ring spec ++
        [("value", toJson K.str), ("other", toJson a.str), ("from", toJson #[K.origin, origin]),
         ("via", toJson #[K.via, via])])) }
    -- A replacement must prove the original atom. In particular, reaching the same cell
    -- or printing the same value is insufficient evidence.
    let cands := (List.range L.starts.size).filter fun i =>
      L.starts[i]!.atom.isSome && (specOf? L.starts[i]!.cell).isSome
    let copyOf (drop : List Nat) (target : Nat) : Option Cand := Id.run do
      let mut known : Std.HashMap Nat Cand := {}
      let mut queue : Array Nat := #[]
      for i in [0:starts.size] do
        if drop.contains i then continue
        let F := starts[i]!.2
        let some j := F.atom | continue
        unless known.contains j do
          known := known.insert j F
          queue := queue.push j
      let mut i := 0
      while i < queue.size do
        if let some F := known[target]? then return some F
        let j := queue[i]!
        let F := known[j]!
        for cp in bySrc[j]! do
          unless known.contains cp.dst do
            known := known.insert cp.dst {
              atom := some cp.dst
              str := L.atoms[cp.dst]!.str
              origin := F.origin
              via := F.via.push cp.label }
            queue := queue.push cp.dst
        i := i + 1
      return none
    let mut removed : List Nat := []
    for i in cands do
      let F := L.starts[i]!
      let some target := F.atom | continue
      if (copyOf [i] target).isSome then res := { res with alone := res.alone + 1 }
      let some G := copyOf (i :: removed) target | continue
      let some spec := specOf? F.cell | continue
      removed := i :: removed
      res := { res with derivable := res.derivable.push (Json.mkObj (cellJson ring spec ++ [
        ("name", toJson F.name.toString), ("value", toJson F.str), ("copied", toJson G.str),
        ("from", toJson G.origin), ("via", toJson G.via)])) }
  return res

/-- Why the closure decides each fact (`ComputeClosure.Trace`), by index: `rings[i]`, `atoms[m]`
(a property, or a subset/dimension value statement from `nProps` on; a value statement's `dart`
gives the DaRT cell it states when read on the left and on the right of a ring, `null` for none,
and an equation's `dart_rhs` the same for its right side), and the groups of the
closure's input (`units` per ring, `rules`' schemas, `relations`' links). Each `facts` row is
`[ring, atom, right, value, step…]` with step `["u", g]`, `["s", g, i]` (schema `i` of rule `g`
at the row's ring) or `["l", g, i]` (link `i` of relation `g`, for the row's atom and side).
`facts` has the atoms below `atoms`' length; the local atoms' rows (atom `atoms.size + j` is the
row's ring's local statement `j`, listed in `local_atoms` by ring) are in `local_facts`, with step
`["u", g]` or `["r", g, i]` (schema `i` of `ring_rules[g]`, a ring's copies). -/
private def provenanceJson (out : ComputeClosure.Output) (inhabitedRings : Array String) : Json :=
  let b (x : Bool) : Json := toJson (if x then 1 else 0)
  -- each side of a value statement as DaRT cells, read on the left and on the right
  let reads : Option (Name × Bool) → Json
    | some (h, op) =>
      Json.arr #[readingJson (dartReading? h op false), readingJson (dartReading? h op true)]
    | none => Json.null
  let atoms := out.propNames.map (toJson ·.toString) ++
    (out.vals.zip out.valSides).map fun (q, sd) => Json.mkObj ([
      ("head", toJson q.head.toString), ("value", toJson q.value),
      ("about_op", toJson q.aboutOp), ("eq", toJson q.isEq), ("dart", reads sd.lhs)] ++
      if q.isEq then [("dart_rhs", reads sd.rhs)] else [])
  let rules := (out.ruleNames.toList.zip out.input.schemas).map fun (n, ss) => Json.mkObj [
    ("name", toJson n.toString),
    ("schemas", Json.arr (ss.map fun s => Json.arr (s.map fun l =>
      Json.arr #[toJson l.prop, b l.right, b l.pos]).toArray).toArray)]
  let relations := (out.linkNames.toList.zip out.input.links).map fun (n, ls) => Json.mkObj [
    ("name", toJson n.toString),
    ("links", Json.arr (ls.map fun lk =>
      Json.arr #[toJson lk.src, toJson lk.dst, toJson (relKindStr lk.kind), b lk.value]).toArray)]
  let rows := out.trace.toArray.qsort (fun (a, _) (c, _) =>
    a.ring < c.ring || (a.ring == c.ring && (a.prop < c.prop ||
      (a.prop == c.prop && !a.right && c.right))))
  let row := fun ((f, v, why) : PropertyFact × Bool × ComputeClosure.Trace.Why) =>
    let step : Array Json := match why with
      | .unit g => #[toJson "u", toJson g]
      | .schema g i => #[toJson "s", toJson g, toJson i]
      | .ringSchema g i => #[toJson "r", toJson g, toJson i]
      | .link g i => #[toJson "l", toJson g, toJson i]
    Json.arr (#[toJson f.ring, toJson f.prop, b f.right, b v] ++ step)
  let (globalRows, localRows) := rows.partition (·.1.prop < out.nAtoms)
  let localAtoms := (out.locals.zipIdx.filter (!·.1.atoms.isEmpty)).map fun (L, n) => Json.mkObj [
    ("ring", toJson n),
    ("atoms", Json.arr (L.atoms.map fun a => Json.mkObj [
      ("head", toJson a.cell.head.toString), ("op", toJson a.cell.op),
      ("dart", readingJson ((ComputeClosure.specOf? a.cell).map (·, a.cell.op))),
      ("value", toJson a.str)]))]
  let ringRules := (out.ringRuleNames.toList.zip out.input.ringSchemas).map fun (n, ss) =>
    Json.mkObj [
      ("ring", toJson n.toString),
      ("schemas", Json.arr (ss.map fun (_, s) => Json.arr (s.map fun l =>
        Json.arr #[toJson l.prop, b l.right, b l.pos]).toArray).toArray)]
  Json.mkObj [
    ("rings", toJson (out.ringNames.map (·.toString))),
    ("inhabited_rings", toJson inhabitedRings),
    ("atoms", Json.arr atoms),
    ("units", toJson (out.unitNames.map (·.toString))),
    ("rules", Json.arr rules.toArray),
    ("relations", Json.arr relations.toArray),
    ("facts", Json.arr (globalRows.map row)),
    ("local_atoms", Json.arr localAtoms),
    ("ring_rules", Json.arr ringRules.toArray),
    ("local_facts", Json.arr (localRows.map row))]

private def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.mkStr Name.anonymous

/-- The `@[dart_*]`-tagged declarations of `modules`, without the closure. -/
unsafe def exportBase (modules : List String) : IO UInt32 := do
  let modules : Array Name :=
    if modules.isEmpty then #[`DartLean] else (modules.map parseModuleName).toArray
  let env ← importModules (modules.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
  let root := (← IO.currentDir).toString
  IO.println (Json.mkObj (ExportAttributes.exportFields env root)).pretty
  return 0

/-- The `@[dart_*]`-tagged declarations of `DartLean` and `modules`, and the verified closure. -/
unsafe def exportClosure (modules : List String) : IO UInt32 := do
  let modules := #[`DartLean] ++ (modules.map parseModuleName).toArray
  let env ← importModules (modules.map ({ module := · })) {} (trustLevel := 1024) (loadExts := true)
  let opts : Options := ((({} : Options).set `Elab.async false).set `maxHeartbeats (0 : Nat)).set
    `maxRecDepth (1000000 : Nat)
  let ctx : Core.Context := { fileName := "<export_results>", fileMap := default, options := opts,
                              maxHeartbeats := 0, maxRecDepth := 1000000 }
  let (out, cstate, _) ← ComputeClosure.run.toIO ctx { env }
  -- each stated value printed as the closure prints the values it derives
  let (factValues, _) ← ComputeClosure.statedValues.run'.toIO ctx { env }
  discard <| ComputeClosure.checkImplications.toIO ctx { env }
  -- the property facts a `@[dart_ring_property]` declaration states (a symmetric one, both sides)
  let mut stated : Std.HashSet (Name × Name × Bool) := {}
  for e in DartLean.dartRingPropertyExtension.getState env do
    let sides := if e.side matches .unspecified then [false, true] else [e.side matches .right]
    for r in sides do stated := stated.insert (e.ringName, e.propName, r)
  let facts := out.state.toArray.qsort fun (a, _) (b, _) =>
    a.ring < b.ring || (a.ring == b.ring && (a.prop < b.prop ||
      (a.prop == b.prop && !a.right && b.right)))
  let nProps := out.propNames.size
  let derived := facts.filterMap fun (f, v) =>
    if f.prop ≥ nProps then none else
    let ring := out.ringNames[f.ring]!
    let prop := out.propNames[f.prop]!
    if stated.contains (ring, prop, f.right) then none
    else some <| Json.mkObj [
      ("ring", toJson ring.toString),
      ("prop", toJson prop.toString),
      ("side", toJson (sideStr f.right)),
      ("holds", toJson v),
      ("source", toJson "closure")]
  -- the subset/dimension values the closure decides, unless a `@[dart_ring_fact]` states them
  let mut statedFacts : Std.HashSet (Name × Bool × Nat × Bool × String) := {}
  for e in DartLean.dartRingFactExtension.getState env do
    statedFacts := statedFacts.insert (e.ringName, e.isDimension, e.dartId, e.op,
      (factValues.find? e.name).getD e.value)
  let derivedFacts := facts.filterMap fun (f, v) => do
    guard (f.prop ≥ nProps && f.prop < out.nAtoms && v)
    let q := out.vals[f.prop - nProps]!
    guard !q.isEq
    -- the statement is about `Rᵐᵒᵖ` when exactly one of the two says so
    let (spec, op) ← dartReading? q.head q.aboutOp f.right
    let ring := out.ringNames[f.ring]!
    guard !statedFacts.contains (ring, spec.isDimension, spec.dartId, op, q.value)
    return Json.mkObj [
      ("ring", toJson ring.toString),
      ("kind", toJson (if spec.isDimension then "dimension" else "subset")),
      ("id", toJson spec.dartId),
      ("op", toJson op),
      ("value", toJson q.value),
      ("source", toJson "closure")]
  -- local values: per DART cell, the chosen one, and the other true ones
  let lv ← IO.ofExcept (localValues out)
  let derivedFacts := derivedFacts ++ lv.facts
  let skipJson := out.skips.map fun s => Json.mkObj [("decl", toJson s.decl), ("reason", toJson s.reason)]
  let root := (← IO.currentDir).toString
  -- meta-property refutations
  let (checkedNegatives, _, _) ← (ComputeClosure.checkedNegativeTags out.propNames).toIO ctx cstate
  let mpr := ComputeClosure.computeRefutations env out.propNames out.links out.state out.mpForward
    checkedNegatives
  -- the kernel checks each refutation, in the environment holding `DartClosure.sound`
  let refutations := mpr.derived ++ mpr.contradictions.filter (fun (key, _) =>
    !mpr.derived.any (·.1 == key))
  discard <| (ComputeClosure.checkRefutations out.ringNames out.families out.propNames
    refutations out.mpForward ComputeClosure.fuel).toIO ctx cstate
  let (inhabitedRings, _, _) ← (ComputeClosure.inhabitedRings out.ringNames out.families).toIO ctx cstate
  let entry := fun ((key, r) : ComputeClosure.MPKey × ComputeClosure.MPReason) =>
    ComputeClosure.MPRefutations.entryJson out.ringNames out.propNames key r
  -- meta-properties the tagged ones give, and tagged ones deletable together
  let forwardJson := out.mpForward.map (ComputeClosure.forwardEntryJson out.propNames)
  let derivableMPs := ComputeClosure.derivableMetaProperties env out.propNames
  let fields := ExportAttributes.exportFields env root [("source", toJson "direct")] derived
    derivedFacts (forwardJson ++ mpr.derived.map entry) factValues.find?
  IO.println (Json.mkObj (fields ++ [("closure", Json.mkObj [
    ("theorem", toJson "DartClosure.sound"),
    ("skipped", Json.arr skipJson),
    ("redundant_metaproperties", Json.arr (mpr.redundant.map (toJson ·.toString))),
    ("metaproperty_contradictions", Json.arr (mpr.contradictions.map entry)),
    ("derivable_metaproperties", Json.arr (derivableMPs.map fun e => Json.mkObj [
      ("name", toJson e.name.toString),
      ("prop", toJson e.propName.toString),
      ("metaprop", toJson e.metaPropName.toString)])),
    ("ring_values", Json.arr lv.values),
    ("alternative_values", Json.arr lv.alternatives),
    ("derivable_ring_facts", Json.arr lv.derivable),
    ("provenance", provenanceJson out inhabitedRings)])])).pretty
  IO.eprintln s!"{facts.size} decided ({derived.size} property facts and {derivedFacts.size} \
    subset/dimension values from the closure alone); {out.skips.size} declarations the closure \
    doesn't cover"
  for s in out.skips do IO.eprintln s!"  skipped {s.decl}: {s.reason}"
  IO.eprintln s!"{mpr.derived.size} meta-property refutations from the closure alone, \
    {mpr.redundant.size} stated ones it also gives, {mpr.contradictions.size} contradicting a \
    tagged meta-property"
  for (key, _) in mpr.contradictions do
    IO.eprintln s!"  contradiction: ¬ MP_{key.1} {out.propNames[key.2]!}"
  IO.eprintln s!"all {mpr.derived.size} kernel-checked (from closure lookups, or one implication \
    step)"
  IO.eprintln s!"{out.mpForward.size} meta-properties the tagged ones give along the implications \
    (kernel-checked), {derivableMPs.size} tagged ones deletable together"
  let nLocal := out.locals.foldl (· + ·.atoms.size) 0
  let nTrue := out.state.fold (fun c f v => if f.prop ≥ out.nAtoms && v then c + 1 else c) 0
  IO.eprintln s!"{nLocal} local values ({nTrue} true), \
    {out.ringCopies.foldl (· + ·.size) 0} ring schemas; {lv.values.size} ring-specific values \
    for DART cells ({lv.fallback} by the trace alone), {lv.alternatives.size} alternative values, \
    {lv.alone} ring-specific facts the ring's other values give each on its own \
    ({lv.derivable.size} listed as derivable)"
  return if mpr.contradictions.isEmpty then 0 else 1

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (flags, modules) := args.partition (·.startsWith "--")
  if let some f := flags.find? (· != "--closure") then
    IO.eprintln s!"unknown option {f}"; return 2
  if flags.contains "--closure" then
    exportClosure modules
  else
    exportBase modules
