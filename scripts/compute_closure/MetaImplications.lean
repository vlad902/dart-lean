import Lean

/-!
# Implications between meta-properties

`mpImplications` lists lemmas `MP_<h₁> P → … → MP_<c> P` (`MP_5_of_MP_6`,
`MP_1_of_MP_2_and_MP_8`, …). The closure runs them both ways:

* forwards (`forwardMPs`): from a property's tagged `@[dart_metaproperty]` proofs to every
  meta-property they give, to a fixpoint. `ComputeClosure.run` (`Elab.lean`) adds each one as a
  kernel-checked theorem `DartClosure.mpForward.MP_<c>.P_<m>` (the lemma applied to the proofs of
  its hypotheses, tagged or derived) and puts those of a relation's kind into the closure's input;
* backwards (`MetaRefute.lean`): a refutation of the conclusion refutes a hypothesis when the
  others hold.

`derivableMPs` picks, per property, tagged meta-properties the others give, all deletable
together.

Pure computations only, so that `Elab.lean` can use them; `MetaRefute.lean` checks each entry
against its lemma's statement.
-/

namespace ComputeClosure

/-- The implications between meta-properties: the lemma, the `k` of each hypothesis `MP_<k> P` in
order, and the `k` of its conclusion. Only implications with no hypothesis beyond meta-properties
of the same `P`. -/
def mpImplications : List (Lean.Name × List Nat × Nat) :=
  [(`DartLean.MP_2_of_MP_1, [1], 2),
   (`DartLean.MP_8_of_MP_1, [1], 8),
   (`DartLean.MP_5_of_MP_6, [6], 5),
   (`DartLean.MP_8_of_MP_7, [7], 8),
   (`DartLean.MP_10_of_MP_3, [3], 10),
   (`DartLean.MP_4_of_MP_16, [16], 4),
   (`DartLean.MP_6_of_MP_16, [16], 6),
   (`DartLean.MP_5_of_MP_16, [16], 5),
   (`DartLean.MP_1_of_MP_2_and_MP_8, [2, 8], 1),
   (`DartLean.MP_12_of_MP_14_of_MP_3, [14, 3], 12),
   (`DartLean.MP_14_of_MP_12_of_MP_13, [12, 13], 14)]

/-- A meta-property `k` of property `m`. -/
abbrev MPKey := Nat × Nat

/-- The `k` of a meta-property `DartLean.MP_<k>`. -/
def mpNumOf? (mp : Lean.Name) : Option Nat :=
  match mp with
  | .str _ s => (s.dropPrefix? "MP_").bind (·.toString.toNat?)
  | _ => none

/-- The meta-properties `k` of one property that `ks` give along `mpImplications`, not in `ks`,
in an order where each comes after its hypotheses: each with the lemma and its hypotheses. -/
def forwardOne (ks : List Nat) : Array (Nat × Lean.Name × List Nat) := Id.run do
  let mut have_ := ks
  let mut out := #[]
  let mut changed := true
  while changed do
    changed := false
    for (lem, hyps, c) in mpImplications do
      if !have_.contains c && hyps.all have_.contains then
        have_ := c :: have_
        out := out.push (c, lem, hyps)
        changed := true
  return out

/-- The meta-properties `holds` give along `mpImplications` and that aren't in `holds`, each after
its hypotheses: with the lemma and the `k` of its hypotheses. -/
def forwardMPs (holds : Array MPKey) : Array (MPKey × Lean.Name × List Nat) := Id.run do
  let mut byProp : Std.HashMap Nat (List Nat) := {}
  for (k, m) in holds do
    byProp := byProp.insert m (k :: (byProp.getD m []))
  let props := byProp.toArray.qsort (·.1 < ·.1)
  let mut out := #[]
  for (m, ks) in props do
    for (c, lem, hyps) in forwardOne ks.eraseDups do
      out := out.push ((c, m), lem, hyps)
  return out

/-- Tagged meta-properties `holds` (the `k`s of one property) that the others give: a largest set
`S` such that `holds \ S` gives every member of `S` along `mpImplications`, so that all of `S`
can be deleted together. Among the largest, the first in the order of `holds`'s subsets as binary
numbers (the first element the lowest bit). -/
def derivableOne (holds : List Nat) : List Nat := Id.run do
  let holds := holds.eraseDups
  let gives (ks : List Nat) (k : Nat) : Bool :=
    ks.contains k || (forwardOne ks).any (·.1 == k)
  -- only a member the others give can be in `S`
  let cands := (holds.filter fun k => gives (holds.erase k) k).toArray
  let mut best : List Nat := []
  for mask in [0:2 ^ cands.size] do
    let s := (List.range cands.size).filterMap fun i =>
      if mask.testBit i then some cands[i]! else none
    if s.length ≤ best.length then continue
    let rest := holds.filter (!s.contains ·)
    if s.all (gives rest) then best := s
  return best

/-- `derivableOne` for each property of the tagged meta-properties `holds`. -/
def derivableMPs (holds : Array MPKey) : Array MPKey := Id.run do
  let mut byProp : Std.HashMap Nat (List Nat) := {}
  for (k, m) in holds do
    byProp := byProp.insert m (byProp.getD m [] ++ [k])
  let mut out := #[]
  for (m, ks) in byProp.toArray.qsort (·.1 < ·.1) do
    for k in derivableOne (ks.toArray.qsort (· < ·)).toList do
      out := out.push (k, m)
  return out

end ComputeClosure
