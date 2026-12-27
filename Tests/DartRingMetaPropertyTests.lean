module

public import DartLean.RingMetaProperty
public import Tests.AxiomHelpers

@[expose] public section

/-!
# Tests for the `@[dart_metaproperty]` attribute

See `DartLean/Attributes.lean`.
-/

universe u

namespace DartLean.Tests

@[dart_property]
def P_9201 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9202 : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

/-- Not tagged `@[dart_property]`, for the "untagged property" reject case below. -/
def P_9299 : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

/-- Holds of every property. -/
def MP_9201 : RingMetaProperty where
  metaPred _ := True
  well_defined _ _ := trivial

/-- Holds of no property. -/
def MP_9202 : RingMetaProperty where
  metaPred _ := False
  well_defined _ h := h

/-- A `RingMetaProperty` not named `MP_<k>`, for the "bad meta-property name" reject case below. -/
def NotAMetaProp : RingMetaProperty where
  metaPred _ := True
  well_defined _ _ := trivial

/-- Not a `RingMetaProperty` at all, for the "wrong type" reject case below. -/
def MP_9203 : RingProperty → Prop := fun _ ↦ True

/-! ### Accepted -/

-- A proof that a property satisfies a meta-property is accepted.
@[dart_metaproperty]
theorem C1.MP_9201_P_9202 : MP_9201 P_9202 := trivial

-- So is a refutation.
@[dart_metaproperty]
theorem C2.not_MP_9202_P_9202 : ¬ MP_9202 P_9202 := id

-- A `SymmetricRingProperty` is coerced to a `RingProperty`; the coercion is seen through.
@[dart_metaproperty]
theorem C3.MP_9201_P_9201 : MP_9201 P_9201 := trivial

-- An explicit universe parameter is accepted.
@[dart_metaproperty]
theorem C4.not_MP_9202_P_9201.{v} : ¬ MP_9202.{v} P_9201 := id

-- A refutation at a single universe already refutes the meta-property, so it is accepted.
@[dart_metaproperty]
theorem C5.not_MP_9202_P_9202 : ¬ MP_9202.{0} P_9202 := id

-- The standard axioms are accepted.
@[dart_metaproperty]
theorem C6.MP_9201_P_9201 : MP_9201 P_9201 :=
  (Classical.em True).elim (fun _ ↦ trivial) fun h ↦ absurd trivial h

/-! ### Rejected: names and statement shape -/

-- A declaration not named `MP_<k>_P_<n>`/`not_MP_<k>_P_<n>` is rejected.
/-- error: @[dart_metaproperty] declaration must be named `MP_<k>_P_<n>` or `not_MP_<k>_P_<n>` for numerals `k`, `n`, got `DartLean.Tests.C7.notAMetaPropResult` -/
#guard_msgs in
@[dart_metaproperty]
theorem C7.notAMetaPropResult : MP_9201 P_9202 := trivial

-- A `def` is rejected.
/-- error: @[dart_metaproperty] may only be applied to a `theorem`, `DartLean.Tests.C8.MP_9201_P_9202` is not one -/
#guard_msgs in
@[dart_metaproperty]
def C8.MP_9201_P_9202 : MP_9201 P_9202 := trivial

-- The meta-property in the name must match the statement.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C9.MP_9204_P_9202` must state `MP_9204 P_9202`, got
  MP_9201 P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C9.MP_9204_P_9202 : MP_9201 P_9202 := trivial

-- The property in the name must match the statement.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C10.MP_9201_P_9204` must state `MP_9201 P_9204`, got
  MP_9201 P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C10.MP_9201_P_9204 : MP_9201 P_9202 := trivial

-- A `not_` name must state a refutation.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C11.not_MP_9201_P_9202` must state `¬ MP_9201 P_9202`, got
  MP_9201 P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C11.not_MP_9201_P_9202 : MP_9201 P_9202 := trivial

-- A name without `not_` must state a proof.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C12.MP_9202_P_9202` must state `MP_9202 P_9202`, got
  ¬MP_9202 P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C12.MP_9202_P_9202 : ¬ MP_9202 P_9202 := id

-- A statement that isn't `MP_<k> P_<n>` is rejected.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C13.MP_9201_P_9202` must state `MP_9201 P_9202`, got
  MP_9201 P_9202 ∧ True
-/
#guard_msgs in
@[dart_metaproperty]
theorem C13.MP_9201_P_9202 : MP_9201 P_9202 ∧ True := ⟨trivial, trivial⟩

-- A meta-property that isn't a `RingMetaProperty` (so not applied via `DFunLike.coe`) is rejected.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C14.MP_9203_P_9202` must state `MP_9203 P_9202`, got
  MP_9203 P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C14.MP_9203_P_9202 : MP_9203 P_9202 := trivial

-- A meta-property not named `MP_<k>` is rejected.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C15.MP_9201_P_9202` must state `MP_9201 P_9202`, got
  NotAMetaProp P_9202
-/
#guard_msgs in
@[dart_metaproperty]
theorem C15.MP_9201_P_9202 : NotAMetaProp P_9202 := trivial

-- A property not tagged `@[dart_property]` is rejected.
/-- error: @[dart_metaproperty] declaration `DartLean.Tests.C16.MP_9201_P_9299` references `DartLean.Tests.P_9299`, which isn't (yet) a `@[dart_property]`-tagged declaration in scope -/
#guard_msgs in
@[dart_metaproperty]
theorem C16.MP_9201_P_9299 : MP_9201 P_9299 := trivial

-- A proof at a single universe doesn't cover all rings, so it is rejected.
/-- error: @[dart_metaproperty] declaration `DartLean.Tests.C17.MP_9201_P_9202` proves `DartLean.Tests.MP_9201` only at universe `0`; it must hold at every universe (`DartLean.Tests.MP_9201.{u}` for a universe parameter `u`) -/
#guard_msgs in
@[dart_metaproperty]
theorem C17.MP_9201_P_9202 : MP_9201.{0} P_9202 := trivial

/-! ### Rejected: axioms -/

-- A direct `sorry` is rejected.
/--
error: @[dart_metaproperty] declaration `DartLean.Tests.C18.MP_9201_P_9202` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_metaproperty]
theorem C18.MP_9201_P_9202 : MP_9201 P_9202 := sorry

-- A `sorry` in a theorem from another module is not seen here, only by `AxiomCheck`.
@[dart_metaproperty]
theorem C19.MP_9201_P_9202 : MP_9201 P_9202 := absurd importedSorry (by decide)

-- A custom axiom from another module is rejected.
/-- error: @[dart_metaproperty] declaration `DartLean.Tests.C20.MP_9201_P_9202` uses a disallowed axiom: `DartLean.Tests.testAxiom` -/
#guard_msgs in
@[dart_metaproperty]
theorem C20.MP_9201_P_9202 : MP_9201 P_9202 := absurd testAxiom (by decide)

/-! ### Recorded entries -/

open Lean in
/--
info: [(DartLean.Tests.C1.MP_9201_P_9202, (DartLean.Tests.MP_9201, (DartLean.Tests.P_9202, true))),
 (DartLean.Tests.C2.not_MP_9202_P_9202, (DartLean.Tests.MP_9202, (DartLean.Tests.P_9202, false))),
 (DartLean.Tests.C3.MP_9201_P_9201, (DartLean.Tests.MP_9201, (DartLean.Tests.P_9201, true))),
 (DartLean.Tests.C4.not_MP_9202_P_9201, (DartLean.Tests.MP_9202, (DartLean.Tests.P_9201, false))),
 (DartLean.Tests.C5.not_MP_9202_P_9202, (DartLean.Tests.MP_9202, (DartLean.Tests.P_9202, false))),
 (DartLean.Tests.C6.MP_9201_P_9201, (DartLean.Tests.MP_9201, (DartLean.Tests.P_9201, true))),
 (DartLean.Tests.C19.MP_9201_P_9202, (DartLean.Tests.MP_9201, (DartLean.Tests.P_9202, true)))]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartMetaProperties
  let entries := entries.filter fun e ↦ (`DartLean.Tests).isPrefixOf e.name
  logInfo m!"{entries.map fun e ↦ (e.name, e.metaPropName, e.propName, e.holds)}"

end DartLean.Tests
