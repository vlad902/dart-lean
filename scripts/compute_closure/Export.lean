import Lean.Util.Path
import Lean.Data.Json
import DartLean.Attributes

/-!
# `@[dart_*]` declarations as JSON

The JSON fields `lake exe export_results` prints; with `--closure` it adds the closure's results to
the same fields.
-/

open Lean

private def parseModuleName (s : String) : Name :=
  (s.splitOn ".").foldl Name.mkStr Name.anonymous

/-- `filename` relative to `root` (the repo root), if it's underneath it; otherwise unchanged. -/
private def relativeFilename (root : String) (filename : String) : String :=
  if root.isPrefixOf filename then
    ((filename.drop root.length).dropWhile (· == '/')).toString
  else
    filename

private def propertyEntryToJson (root : String) (e : DartLean.DartPropertyEntry) : Json :=
  Json.mkObj [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("symmetric", toJson e.symmetric)
  ]

private def dartRuleSideToJson : DartLean.DartRuleSide → Json
  | .unspecified => toJson "unspecified"
  | .left => toJson "left"
  | .right => toJson "right"
  | .leftAndRight => toJson "left_and_right"
  | .leftOrRight => toJson "left_or_right"

private def theoremAtomToJson (a : DartLean.DartTheoremAtom) : Json :=
  let common := [
    ("side", dartRuleSideToJson a.side),
    ("mode", toJson (if a.negated then "lacks" else "has"))]
  let factKind (isDimension : Bool) := toJson (if isDimension then "dimension" else "subset")
  Json.mkObj <| common ++ match a.kind with
    | .property => [("kind", toJson "property"), ("prop", toJson a.propName.toString)]
    | .fact isDimension k value =>
      [("kind", factKind isDimension), ("id", toJson k), ("value", toJson value)]
    | .factEq isDimension k k' =>
      [("kind", factKind isDimension), ("id", toJson k), ("equals_id", toJson k')]

private def ringTheoremEntryToJson (root : String) (e : DartLean.DartRingTheoremEntry) : Json :=
  Json.mkObj [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("hyps", Json.arr (e.hyps.map theoremAtomToJson)),
    ("concl", Json.arr (e.concl.map theoremAtomToJson)),
    ("is_iff", toJson e.isIff),
    ("symmetric", toJson e.symmetric)
  ]

private def metaPropertyEntryToJson (root : String) (extra : List (String × Json))
    (e : DartLean.DartMetaPropertyEntry) : Json :=
  Json.mkObj ([
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("metaprop", toJson e.metaPropName.toString),
    ("prop", toJson e.propName.toString),
    ("holds", toJson e.holds)
  ] ++ extra)

private def ringEntryToJson (root : String) (e : DartLean.DartRingEntry) : Json :=
  Json.mkObj [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("family", toJson e.family),
    ("commutative", toJson e.commutative)
  ]

/-- A `@[dart_ring_property]` entry, with `extra` fields appended. -/
private def ringPropertyEntryToJson (root : String) (extra : List (String × Json))
    (e : DartLean.DartRingPropertyEntry) : Json :=
  Json.mkObj <| [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("ring", toJson e.ringName.toString),
    ("prop", toJson e.propName.toString),
    ("side", dartRuleSideToJson e.side),
    ("holds", toJson e.holds)
  ] ++ extra

/-- A `@[dart_ring_fact]` entry, with `extra` fields appended; its value is `value e.name` when
that is given. -/
private def ringFactEntryToJson (root : String) (extra : List (String × Json))
    (value : Name → Option String) (e : DartLean.DartRingFactEntry) : Json :=
  Json.mkObj <| [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("ring", toJson e.ringName.toString),
    ("kind", toJson (if e.isDimension then "dimension" else "subset")),
    ("id", toJson e.dartId),
    ("op", toJson e.op),
    ("value", toJson ((value e.name).getD e.value))
  ] ++ extra

private def dartRelationSideToJson : DartLean.DartRelationSide → Json
  | .fixed => toJson "fixed"
  | .family => toJson "family"
  | .member => toJson "member"

private def ringRelationEntryToJson (root : String) (e : DartLean.DartRingRelationEntry) : Json :=
  Json.mkObj [
    ("name", toJson e.name.toString),
    ("file", toJson (relativeFilename root e.filename)),
    ("line", toJson e.line),
    ("relation_type", toJson e.relationType),
    ("first", toJson e.first.toString),
    ("first_side", dartRelationSideToJson e.firstSide),
    ("second", toJson e.second.toString),
    ("second_side", dartRelationSideToJson e.secondSide)
  ]

/-- `entries` sorted by name. -/
private def sortByName {α : Type} (name : α → Name) (entries : Array α) : Array α :=
  entries.qsort fun a b => (name a).toString < (name b).toString

namespace ExportAttributes

/-- The `@[dart_*]` declarations of `env`, as the fields of `export_results`'s JSON object, each
sorted by name. `extra` is appended to every `metaproperties`, `ring_properties` and `ring_facts`
entry, and `moreMetaProperties`/`moreRingProperties`/`moreRingFacts` to those lists. A
`ring_facts` entry's value is `factValue` of its name when that is given, else the value the
attribute printed. -/
def exportFields (env : Environment) (root : String) (extra : List (String × Json) := [])
    (moreRingProperties moreRingFacts moreMetaProperties : Array Json := #[])
    (factValue : Name → Option String := fun _ => none) :
    List (String × Json) :=
  [("properties", Json.arr ((sortByName (·.name) (DartLean.dartPropertyExtension.getState env)).map
      (propertyEntryToJson root))),
   ("ring_theorems", Json.arr ((sortByName (·.name) (DartLean.dartRingTheoremExtension.getState env)).map
      (ringTheoremEntryToJson root))),
   ("metaproperties", Json.arr ((sortByName (·.name) (DartLean.dartMetaPropertyExtension.getState env)).map
      (metaPropertyEntryToJson root extra) ++ moreMetaProperties)),
   ("rings", Json.arr ((sortByName (·.name) (DartLean.dartRingExtension.getState env)).map
      (ringEntryToJson root))),
   ("ring_properties", Json.arr ((sortByName (·.name) (DartLean.dartRingPropertyExtension.getState env)).map
      (ringPropertyEntryToJson root extra) ++ moreRingProperties)),
   ("ring_facts", Json.arr ((sortByName (·.name) (DartLean.dartRingFactExtension.getState env)).map
      (ringFactEntryToJson root extra factValue) ++ moreRingFacts)),
   ("ring_relations", Json.arr ((sortByName (·.name) (DartLean.dartRingRelationExtension.getState env)).map
      (ringRelationEntryToJson root)))]

end ExportAttributes
