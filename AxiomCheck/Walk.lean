import DartLean.Attributes

/-!
# Finding the axioms behind tagged declarations

This file and its importers must not be `module`s: only a non-`module` file loads the proofs of the
theorems it imports.
-/

namespace DartLean.AxiomCheck

open Lean

/-- The names of all `dart_*`-tagged declarations in scope. -/
def taggedDeclarations : CoreM (Array Name) := do
  return (← extractDartProperties).map (·.name) ++ (← extractDartRingTheorems).map (·.name) ++
    (← extractDartMetaProperties).map (·.name) ++ (← extractDartRings).map (·.name) ++
    (← extractDartRingProperties).map (·.name) ++ (← extractDartRingFacts).map (·.name) ++
    (← extractDartRingRelations).map (·.name)

/-- A use of `sorry` or a non-standard axiom. -/
structure BadUse where
  /-- The declaration that mentions the axiom. -/
  user : Name
  /-- The axiom, `sorryAx` for a `sorry`. -/
  ax : Name
  /-- One of the given declarations that depends on `user`. -/
  root : Name

/-- Every use of `sorry` or a non-standard axiom in `roots` and all they depend on. A theorem whose
proof isn't loaded is an axiom to the kernel environment, so it is reported, not skipped. -/
def findBadUses (env : Environment) (roots : Array Name) : Array BadUse := Id.run do
  let env := env.checked.get
  let isBad (c : Name) : Bool :=
    match env.find? c with
    | some (.axiomInfo _) => !([``propext, ``Classical.choice, ``Quot.sound].contains c)
    | some _ => false
    | none => true
  let mut bad := (roots.filter isBad).map fun c => ⟨c, c, c⟩
  let mut seen : Std.HashSet Name := {}
  let mut todo := roots.map fun c => (c, c)
  while !todo.isEmpty do
    let (c, root) := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    let mut used := info.type.getUsedConstants
    if let some v := info.value? (allowOpaque := true) then used := used ++ v.getUsedConstants
    if let .inductInfo v := info then used := used ++ v.ctors
    for d in used do
      if isBad d then bad := bad.push ⟨c, d, root⟩
      unless seen.contains d do todo := todo.push (d, root)
  return bad

/-- Logs an error for each `sorry` or non-standard axiom that the tagged declarations in scope depend
on. -/
def checkTaggedDeclarations : CoreM Unit := do
  let tagged ← taggedDeclarations
  if tagged.isEmpty then throwError "no tagged declarations found"
  let bad := findBadUses (← getEnv) tagged
  for b in bad do
    let what := if b.ax == ``sorryAx then m!"contains `sorry`" else m!"uses the axiom `{b.ax}`"
    logError m!"`{b.user}` {what} (tagged declaration `{b.root}` depends on it)"
  if bad.isEmpty then
    logInfo m!"{tagged.size} tagged declarations use only the standard axioms"

end DartLean.AxiomCheck
