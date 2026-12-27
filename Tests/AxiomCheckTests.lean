import AxiomCheck.Walk
import Tests.DartRingPropTests
import Tests.DartRingTheoremTests
import Tests.DartRingMetaPropertyTests

/-!
# Tests for `AxiomCheck`

The tagged declarations of the other test files that reach a `sorry` through an import, which the
`dart_*` attributes accept, are found here.
-/

namespace DartLean.Tests

open Lean AxiomCheck

/-- The uses `findBadUses` finds from `root`. -/
def badUses (root : Name) : CoreM (Array (Name × Name)) := do
  return (findBadUses (← getEnv) #[root]).map fun b => (b.user, b.ax)

/-- info: #[(`DartLean.Tests.importedSorry, `sorryAx)] -/
#guard_msgs in
#eval badUses ``T_9124

/-- info: #[(`DartLean.Tests.importedSorryNat, `sorryAx)] -/
#guard_msgs in
#eval badUses ``T_9125

/-- info: #[(`DartLean.Tests.importedSorry, `sorryAx)] -/
#guard_msgs in
#eval badUses ``C19.MP_9201_P_9202

/-- info: #[(`DartLean.Tests.importedSorryNat, `sorryAx)] -/
#guard_msgs in
#eval badUses ``P_9006

-- A theorem that uses only the standard axioms passes.
/-- info: #[] -/
#guard_msgs in
#eval badUses ``T_9127

-- A custom axiom is found behind an import, and when it is itself the declaration checked.
/-- info: #[(`DartLean.Tests.importedViaAxiom, `DartLean.Tests.testAxiom)] -/
#guard_msgs in
#eval badUses ``importedViaAxiom

/-- info: #[(`DartLean.Tests.testAxiom, `DartLean.Tests.testAxiom)] -/
#guard_msgs in
#eval badUses ``testAxiom

-- The tagged declarations are the ones checked.
/-- info: true -/
#guard_msgs in
#eval return (← taggedDeclarations).contains ``T_9124

end DartLean.Tests
