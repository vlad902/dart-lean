module

public import DartLean.RingProperty
public import Tests.AxiomHelpers

@[expose] public section

/-!
# Tests for the `@[dart_property]` attribute

See `DartLean/Attributes.lean`. These cover the accept/reject cases exercised by hand while
developing the attribute, kept here as regression tests.
-/

namespace DartLean.Tests

-- A sorry-free `SymmetricRingProperty` named `P_<n>` is accepted.
@[dart_property]
def P_9001 : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h
  symmetric _ := inferInstance

-- A sorry-free plain `RingProperty` (not `SymmetricRingProperty`) is also accepted.
@[dart_property]
def P_9002 : RingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h

-- A declaration containing `sorry` is rejected.
/--
error: @[dart_property] declaration `DartLean.Tests.P_9003` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_property]
def P_9003 : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := by sorry
  symmetric _ := inferInstance

-- A declaration containing `sorry` is rejected.
/--
error: @[dart_property] declaration `DartLean.Tests.P_9004` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_property]
def P_9004 : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h
  symmetric _ := sorry

-- A declaration not named `P_<n>` is rejected.
/-- error: @[dart_property] declaration must be named `P_<n>` for a numeral `n`, got `DartLean.Tests.notAPropName` -/
#guard_msgs in
@[dart_property]
def notAPropName : SymmetricRingProperty where
  toPred R := IsDomain R
  well_defined φ h := φ.isDomain_iff.mp h
  symmetric _ := inferInstance

-- A declaration whose type isn't `RingProperty`/`SymmetricRingProperty` is rejected.
/-- error: @[dart_property] may only be applied to a `RingProperty` or `SymmetricRingProperty`, but `DartLean.Tests.P_9005` has type `ℕ` -/
#guard_msgs in
@[dart_property]
def P_9005 : Nat := 5

-- A `sorry` reached through a definition from another module is rejected.
/-- error: @[dart_property] declaration `DartLean.Tests.P_9006` contains `sorry` -/
#guard_msgs in
@[dart_property]
def P_9006 : RingProperty where
  toPred _R := importedSorryNat = importedSorryNat
  well_defined _ h := h

-- A custom axiom is rejected.
/-- error: @[dart_property] declaration `DartLean.Tests.P_9007` uses a disallowed axiom: `DartLean.Tests.testAxiom` -/
#guard_msgs in
@[dart_property]
def P_9007 : RingProperty where
  toPred _R := True
  well_defined _ _ := absurd testAxiom (by decide)

end DartLean.Tests
