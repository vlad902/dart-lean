module

/-!
# Helpers for the axiom tests

Declarations that depend on `sorry` or a custom axiom, in a module of their own so
`Tests/DartRingPropTests.lean`, `Tests/DartRingTheoremTests.lean` and
`Tests/DartRingMetaPropertyTests.lean` can check that the `dart_*` attributes see through an
import.
-/

@[expose] public section

namespace DartLean.Tests

/-- A custom axiom, which the `dart_*` attributes must reject. -/
axiom testAxiom : (1 : Nat) = 2

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem importedSorry : (1 : Nat) = 2 := sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
def importedSorryNat : Nat := sorry

end DartLean.Tests
