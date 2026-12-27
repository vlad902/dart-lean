module

/-!
# Helpers for the axiom tests

Declarations that depend on `sorry` or a custom axiom, in a module of their own so
`Tests/DartRingPropTests.lean`, `Tests/DartRingTheoremTests.lean` and
`Tests/DartRingMetaPropertyTests.lean` can check what the `dart_*` attributes see through an
import, and `Tests/AxiomCheckTests.lean` that `AxiomCheck` sees the rest.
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

/-- A theorem that uses a custom axiom. -/
theorem importedViaAxiom : (1 : Nat) = 2 := testAxiom

end DartLean.Tests
