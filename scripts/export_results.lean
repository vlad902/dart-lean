import Lean.Data.Json
import compute_closure.Elab
import compute_closure.Export
import compute_closure.MetaRefute

/-!
# Exporting the `dart_*`-tagged declarations, and their closure

Usage: `lake exe export_results [--closure [--lenient]] [MODULE...] > results.json`.

Without `--closure`: dumps every `@[dart_*]`-tagged declaration (see `DartLean/Attributes.lean`) as
JSON, analogous to equational_theories's `scripts/export_implications.lean`. With no `MODULE`
arguments it imports `DartLean` (the whole project); otherwise exactly the given modules. Only
declarations reachable from the imported modules show up, since tagging happens as a side effect of
compiling them.

With `--closure` (which always imports all of `DartLean`): the verified ring-property closure.
Loads `DartLean`, adds the closure's input and the theorem `DartClosure.sound` (see
`scripts/compute_closure/Elab.lean`), with every proof checked by the kernel, then evaluates
`DartLean.Closure.closure DartClosure.input ComputeClosure.fuel`, the term `DartClosure.sound` is
about. `DartClosure.sound` says each property fact it decides holds: for a family `R_n`, that every
member has (or lacks) the property.

The closure output has every field the plain export prints, with each `ring_properties` entry
and `ring_facts` entry marked `"source": "direct"`, followed by an entry `"source": "closure"` (no
declaration, file or line) for each property fact, or subset/dimension value, the closure decides
that no direct entry states. `metaproperties` gets the same marking, plus an entry
`"holds": false, "source": "closure"` for each meta-property refutation the closure gives that no
`@[dart_metaproperty]` declaration states (`scripts/compute_closure/MetaRefute.lean`), with its
`reason`: the relation and the two rings (`"relation"`, `"has"`, `"lacks"`, `"side"`), or the
implication lemma and the refuted meta-property (its conclusion) it comes from (`"lemma"`, `"via"`). A
top-level `closure` field names the theorem, lists the declarations left out of it, the stated
refutations the closure gives without them (`redundant_metaproperties`, which can be deleted),
any refutation of a tagged meta-property (`metaproperty_contradictions`), the refutations the kernel
rejected (`rejected_metaproperties`, left out of `metaproperties`), and `provenance`: the
step that decided each fact (`provenanceJson`), from an unverified copy of the closure
(`scripts/compute_closure/Trace.lean`) that must decide exactly the same facts.

What is proved: the kernel checks every input of the closure and `DartClosure.sound`, which uses no
axiom beyond `propext`, `Classical.choice` and `Quot.sound` (checked at each run). Every fact is
about the universe-0 instances `P_m.{0}` and `R_n.{0}`. What is not kernel-checked:

* the values printed, computed by compiled code (the closure's evaluation), trusted as far as the
  compiler is;
* the step from an index to the name printed for it. The kernel checks, by `rfl`, that each index of
  `DartClosure.tables` is the ring, property or value statement whose name the output prints for
  it (`DartClosure.label.*`), but the printing is ordinary code. A value statement's label (its
  subset or dimension, and the value printed) is checked against its statement's shape by
  `ComputeClosure.valueLabelOK`, also ordinary code; a value statement that fails is listed in
  `skipped` and none of its values are printed;
* `provenance`, from an unverified copy of the closure that must decide the same facts.

Each meta-property refutation is a kernel-checked theorem, using only the three axioms above,
whose only premises are lookups into the closure's evaluation (`DartClosure.mpRefute.*`: two, or
three for an `MP_15` one), or a checked implication step (`DartClosure.mpStep.*`). One the kernel
rejects is listed in `rejected_metaproperties` and left out of `metaproperties`.

Declarations the kernel rejects are skipped and listed. Any such skip (other than theorems the
closure doesn't cover by design), a value statement whose label fails, a rejected meta-property
refutation, or a meta-property contradiction makes the exit status 1 (the output is still
written) unless `--lenient` is given. The exit status is the only signal for these in CI. With `CLOSURE_DEBUG` set, the value statements and each
failed tactic are printed to stderr.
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

/-- Why the closure decides each fact (`ComputeClosure.Trace`), by index: `rings[i]`, `atoms[m]`
(a property, or a subset/dimension value statement from `nProps` on; a value statement's `dart`
gives the DaRT cell it states when read on the left and on the right of a ring, `null` for none,
and an equation's `dart_rhs` the same for its right side), and the groups of the
closure's input (`units` per ring, `rules`' schemas, `relations`' links). Each `facts` row is
`[ring, atom, right, value, step…]` with step `["u", g]`, `["s", g, i]` (schema `i` of rule `g`
at the row's ring) or `["l", g, i]` (link `i` of relation `g`, for the row's atom and side). -/
private def provenanceJson (out : ComputeClosure.Output) : Json :=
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
  let facts := rows.map fun (f, v, why) =>
    let step : Array Json := match why with
      | .unit g => #[toJson "u", toJson g]
      | .schema g i => #[toJson "s", toJson g, toJson i]
      | .link g i => #[toJson "l", toJson g, toJson i]
    Json.arr (#[toJson f.ring, toJson f.prop, b f.right, b v] ++ step)
  Json.mkObj [
    ("rings", toJson (out.ringNames.map (·.toString))),
    ("atoms", Json.arr atoms),
    ("units", toJson (out.unitNames.map (·.toString))),
    ("rules", Json.arr rules.toArray),
    ("relations", Json.arr relations.toArray),
    ("facts", Json.arr facts)]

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

/-- The `@[dart_*]`-tagged declarations of `DartLean` and the verified closure. -/
unsafe def exportClosure (strict : Bool) : IO UInt32 := do
  let env ← importModules #[{ module := `DartLean }] {} (trustLevel := 1024) (loadExts := true)
  let opts : Options := ((({} : Options).set `Elab.async false).set `maxHeartbeats (0 : Nat)).set
    `maxRecDepth (1000000 : Nat)
  let ctx : Core.Context := { fileName := "<export_results>", fileMap := default, options := opts,
                              maxHeartbeats := 0, maxRecDepth := 1000000 }
  let (out, cstate, _) ← ComputeClosure.run.toIO ctx { env }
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
    statedFacts := statedFacts.insert (e.ringName, e.isDimension, e.dartId, e.op, e.value)
  let derivedFacts := facts.filterMap fun (f, v) => do
    guard (f.prop ≥ nProps && v)
    -- a value statement whose label failed `valueLabelOK` is listed in `skipped` instead
    guard out.valOK[f.prop - nProps]!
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
  let skipJson := out.skips.map fun s => Json.mkObj [
    ("decl", toJson s.decl), ("reason", toJson s.reason), ("by_design", toJson s.byDesign)]
  let root := (← IO.currentDir).toString
  -- meta-property refutations
  let mpr := ComputeClosure.computeRefutations env out.propNames out.links out.state
  -- the kernel checks each refutation, in the environment holding `DartClosure.sound`
  let (chk, _, _) ← (ComputeClosure.checkRefutations out.ringNames out.families out.propNames
    mpr.derived ComputeClosure.fuel).toIO ctx cstate
  let entry := fun ((key, r) : ComputeClosure.MPKey × ComputeClosure.MPReason) =>
    ComputeClosure.MPRefutations.entryJson out.ringNames out.propNames key r
  -- only the refutations the kernel accepted; the rest are listed under `closure`
  let accepted := mpr.derived.filter (chk.accepted.contains ·.1)
  let fields := ExportAttributes.exportFields env root [("source", toJson "direct")] derived
    derivedFacts (accepted.map entry)
  IO.println (Json.mkObj (fields ++ [("closure", Json.mkObj [
    ("theorem", toJson "DartClosure.sound"),
    ("skipped", Json.arr skipJson),
    ("redundant_metaproperties", Json.arr (mpr.redundant.map (toJson ·.toString))),
    ("metaproperty_contradictions", Json.arr (mpr.contradictions.map entry)),
    ("rejected_metaproperties", Json.arr (chk.rejected.map fun (n, err) =>
      Json.mkObj [("decl", toJson n), ("reason", toJson err)])),
    ("provenance", provenanceJson out)])])).pretty
  let rejected := out.skips.filter (!·.byDesign)
  IO.eprintln s!"{facts.size} decided ({derived.size} property facts and {derivedFacts.size} \
    subset/dimension values from the closure alone), {out.skips.size} skipped \
    ({rejected.size} rejected by the kernel or the value-label check)"
  for s in rejected do IO.eprintln s!"  rejected {s.decl}: {s.reason}"
  IO.eprintln s!"{mpr.derived.size} meta-property refutations from the closure alone, \
    {mpr.redundant.size} stated ones it also gives, {mpr.contradictions.size} contradicting a \
    tagged meta-property"
  for (key, _) in mpr.contradictions do
    IO.eprintln s!"  contradiction: ¬ MP_{key.1} {out.propNames[key.2]!}"
  IO.eprintln s!"{chk.checked} of them kernel-checked (from closure lookups, or one implication \
    step), {chk.rejected.size} rejected"
  for (n, err) in chk.rejected do IO.eprintln s!"  rejected {n}: {err}"
  return if strict && !(rejected.isEmpty && mpr.contradictions.isEmpty && chk.rejected.isEmpty)
    then 1 else 0

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let (flags, modules) := args.partition (·.startsWith "--")
  if let some f := flags.find? (!["--closure", "--lenient"].contains ·) then
    IO.eprintln s!"unknown option {f}"; return 2
  if flags.contains "--closure" then
    unless modules.isEmpty do
      IO.eprintln "--closure always imports all of DartLean; it takes no MODULE arguments"
      return 2
    exportClosure (strict := !flags.contains "--lenient")
  else
    if flags.contains "--lenient" then IO.eprintln "--lenient only applies with --closure"; return 2
    exportBase modules
