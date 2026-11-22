module

public import DartLean.RingProperty
public import Tests.AxiomHelpers

@[expose] public section

/-!
# Tests for the `@[dart_ring_theorem]` attribute

See `DartLean/Attributes.lean`. These cover the accept/reject cases exercised by hand while
developing the attribute, kept here as regression tests.
-/

namespace DartLean.Tests

@[dart_property]
def P_9101 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9102 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9103 : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

@[dart_property]
def P_9104 : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

/-- Always `False` — put in hypothesis position to make a theorem provable via `False.elim`
regardless of what its conclusion says, so shape-only test theorems below don't need mathematical
content (`P_9103.left R`/`P_9103.right R` are always `True`, so e.g. `¬ P_9103.left R` genuinely
isn't provable on its own; a `False` hypothesis sidesteps that). -/
@[dart_property]
def P_9198 : SymmetricRingProperty where
  toPred _R := False
  well_defined _ h := False.elim h
  symmetric h := False.elim h

/-- Not tagged `@[dart_property]`, for the "untagged property" reject case below. -/
def P_9199 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

/-- A `RingProperty` not named `P_<n>`, for the "bad property name" reject case below. -/
def NotAProp : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

variable {R : Type*} [Ring R]

-- A bare-atom implication (`P R → P R`) is accepted; both atoms are DART side `0`
-- (unspecified/non-chiral), so the rule is symmetric.
@[dart_ring_theorem]
theorem T_9101 : P_9101 R → P_9102 R := fun _ ↦ trivial

-- A `↔` between conjunctions of bare/`.left`/`.right` atoms is accepted.
@[dart_ring_theorem]
theorem T_9102 : P_9103.left R ↔ P_9101 R ∧ P_9104.left R := ⟨fun _ ↦ ⟨trivial, trivial⟩, fun _ ↦ trivial⟩

-- A `.left R ∧ .right R` conclusion (DART side `1`) makes the rule symmetric, since swapping
-- left/right throughout reproduces the same clause (as a multiset).
@[dart_ring_theorem]
theorem T_9103 : P_9101 R → P_9103.left R ∧ P_9103.right R := fun _ ↦ ⟨trivial, trivial⟩

-- A single one-sided (`.left`-only) conclusion is *not* symmetric: swapping left/right changes
-- the clause.
@[dart_ring_theorem]
theorem T_9104 : P_9101 R → P_9103.left R := fun _ ↦ trivial

-- A `.left R ∨ .right R` hypothesis (DART side `4`, the disjunctive-hypothesis convention) is
-- accepted and is symmetric (self-swap-invariant), matching `T_8`'s shape.
@[dart_ring_theorem]
theorem T_9105 : P_9103.left R ∨ P_9103.right R → P_9101 R := fun _ ↦ trivial

-- A bare atom applied at `Rᵐᵒᵖ` instead of the theorem's own ring variable isn't a recognized
-- shape (this attribute doesn't try to recognize it as the equivalent side-`0` fact).
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9106` has an atom `P_9101
  Rᵐᵒᵖ` that isn't a recognized `ring_deduced`-shaped fact (expected `P R`, `P.left R`, `P.right R`, or `P.left R ∨ P.right R`, for the theorem's ring variable)
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9106 : P_9103.right R ↔ P_9101 Rᵐᵒᵖ := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩

-- A declaration not named `T_<n>` or `T_<n>_<k>` is rejected.
/-- error: @[dart_ring_theorem] declaration must be named `T_<n>` or `T_<n>_<k>` for numerals `n` and `k ≥ 2`, got `DartLean.Tests.notATheoremName` -/
#guard_msgs in
@[dart_ring_theorem]
theorem notATheoremName : P_9101 R → P_9102 R := fun _ ↦ trivial

-- A further row `T_<n>/LOG_<k>.yaml` is named `T_<n>_<k>`, and is recorded under that name.
@[dart_ring_theorem]
theorem T_9101_2 : P_9102 R → P_9101 R := fun _ ↦ trivial

-- `k` is a numeral at least `2` (`T_<n>/LOG.yaml` is row `1`, named `T_<n>`).
/-- error: @[dart_ring_theorem] declaration must be named `T_<n>` or `T_<n>_<k>` for numerals `n` and `k ≥ 2`, got `DartLean.Tests.T_9101_1` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9101_1 : P_9102 R → P_9101 R := fun _ ↦ trivial

/-- error: @[dart_ring_theorem] declaration must be named `T_<n>` or `T_<n>_<k>` for numerals `n` and `k ≥ 2`, got `DartLean.Tests.T_9101_left` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9101_left : P_9102 R → P_9101 R := fun _ ↦ trivial

/-- error: @[dart_ring_theorem] declaration must be named `T_<n>` or `T_<n>_<k>` for numerals `n` and `k ≥ 2`, got `DartLean.Tests.T_9101_2_3` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9101_2_3 : P_9102 R → P_9101 R := fun _ ↦ trivial

open Lean in
/-- info: [DartLean.Tests.T_9101_2] -/
#guard_msgs in
#eval show CoreM Unit from do
  let names := (← DartLean.extractDartRingTheorems).map (·.name)
  logInfo m!"{names.filter fun n ↦ n.toString.startsWith "DartLean.Tests.T_9101_"}"

-- A declaration that isn't a `theorem` (e.g. a `def`) is rejected.
/-- error: @[dart_ring_theorem] may only be applied to a `theorem`, `DartLean.Tests.T_9107` is not one -/
#guard_msgs in
@[dart_ring_theorem]
def T_9107 : Prop := P_9101 R → P_9102 R

-- A statement that's neither an implication nor an iff (just a bare atom) is rejected.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9108` must state an implication (`→`) or equivalence (`↔`) between ring-property clauses, got `P_9101
  R`
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9108 : P_9101 R := trivial

-- A negated atom (`¬ P R`, DART's `lacks` mode) is accepted: `Not` is peeled off before
-- dispatching on the shape underneath, matching `T_572`'s real use (`P_3 R ∧ ¬ P_5 R →
-- ¬ P_100.left R`).
@[dart_ring_theorem]
theorem T_9109 : ¬ P_9101 R → P_9102 R := fun h ↦ absurd trivial h

-- A disjunction of `.left`/`.right` atoms for *different* properties isn't the side-`4`
-- disjunctive-hypothesis shape, and is rejected.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9110` has a disjunctive atom `P_9103.left R ∨
  P_9104.right R` that isn't `P.left R ∨ P.right R` for a single `P`
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9110 : P_9103.left R ∨ P_9104.right R → P_9101 R :=
  fun h ↦ h.elim (fun _ ↦ trivial) (fun _ ↦ trivial)

-- An atom about a property that isn't `@[dart_property]`-tagged is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9111` references `DartLean.Tests.P_9199`, which isn't (yet) a `@[dart_property]`-tagged declaration in scope -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9111 : P_9199 R → P_9101 R := fun _ ↦ trivial

-- An atom about a property not named `P_<n>` is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9112` has an atom about `DartLean.Tests.NotAProp`, which isn't named `P_<n>` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9112 : NotAProp.left R → P_9101 R := fun _ ↦ trivial

-- `mergeLeftRightPairs` folds `T_9103`'s `.left R ∧ .right R` conclusion back into one side-`1`
-- (`leftAndRight`) atom, matching DART's own `ring_deduced` encoding one-for-one (see the module
-- docstring in `DartLean/Attributes.lean`) — the recorded `concl` has one entry, not two.
open Lean in
/--
info: #[{ propName := `DartLean.Tests.P_9103,
    side := DartLean.DartRuleSide.leftAndRight,
    negated := false,
    kind := DartLean.DartAtomKind.property }]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartRingTheorems
  let some e := entries.find? (·.name == `DartLean.Tests.T_9103)
    | throwError "T_9103 entry not found"
  logInfo m!"{repr e.concl}"

-- A repeated non-complementary atom about the same property (`.left` twice, here) isn't a shape
-- DART ever produces, so `mergeLeftRightPairs` rejects it rather than silently merging/dropping
-- the duplicate.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9113` has 2 atoms about `DartLean.Tests.P_9103` in one clause that aren't a single `.left`/`.right` pair -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9113 : P_9101 R → P_9103.left R ∧ P_9103.left R := fun _ ↦ ⟨trivial, trivial⟩

-- `mergeLeftRightPairs` is keyed on `(propName, kind, negated)`, not just `propName`: a `.left`/`.right`
-- pair that's `¬` on *both* sides (both `lacks`) still merges into one atom, `lacks` on side `4`
-- (`leftOrRight`, `negated := true`): DART's engine reads `lacks` on side `4` as `¬ L ∧ ¬ R`.
@[dart_ring_theorem]
theorem T_9114 : P_9198 R → ¬ P_9103.left R ∧ ¬ P_9103.right R := fun h ↦ False.elim h

open Lean in
/--
info: #[{ propName := `DartLean.Tests.P_9103,
    side := DartLean.DartRuleSide.leftOrRight,
    negated := true,
    kind := DartLean.DartAtomKind.property }]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartRingTheorems
  let some e := entries.find? (·.name == `DartLean.Tests.T_9114)
    | throwError "T_9114 entry not found"
  logInfo m!"{repr e.concl}"

-- `¬ (P.left R ∧ P.right R)` is one atom, `lacks` on side `1` (`leftAndRight`, `negated := true`):
-- DART's engine reads `lacks` on side `1` as `¬ (L ∧ R)`.
@[dart_ring_theorem]
theorem T_9117 : P_9198 R ∧ ¬ (P_9103.left R ∧ P_9103.right R) → P_9102 R := fun _ ↦ trivial

open Lean in
/--
info: #[{ propName := `DartLean.Tests.P_9198,
    side := DartLean.DartRuleSide.unspecified,
    negated := false,
    kind := DartLean.DartAtomKind.property },
  { propName := `DartLean.Tests.P_9103,
    side := DartLean.DartRuleSide.leftAndRight,
    negated := true,
    kind := DartLean.DartAtomKind.property }]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartRingTheorems
  let some e := entries.find? (·.name == `DartLean.Tests.T_9117)
    | throwError "T_9117 entry not found"
  logInfo m!"{repr e.hyps}"

-- A `.left`/`.right` pair for the same property with *different* modes ("has on the left, lacks
-- on the right") is two separate atoms, not a side-`1` fact — DART has no single `ring_deduced`
-- call mixing `has`/`lacks` for one property/side, so `mergeLeftRightPairs` must not merge them.
@[dart_ring_theorem]
theorem T_9115 : P_9198 R → P_9103.left R ∧ ¬ P_9103.right R := fun h ↦ False.elim h

open Lean in
/--
info: #[{ propName := `DartLean.Tests.P_9103,
    side := DartLean.DartRuleSide.left,
    negated := false,
    kind := DartLean.DartAtomKind.property },
  { propName := `DartLean.Tests.P_9103,
    side := DartLean.DartRuleSide.right,
    negated := true,
    kind := DartLean.DartAtomKind.property }]
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartRingTheorems
  let some e := entries.find? (·.name == `DartLean.Tests.T_9115)
    | throwError "T_9115 entry not found"
  logInfo m!"{repr e.concl}"

-- An extra `[Nontrivial R]` hypothesis, inserted right after `[Ring R]` (as `T_225` does), is
-- accepted: `parseTheoremStatement` peels it off before parsing `hyps → concl`. It is
-- simply consumed and doesn't show up anywhere in the recorded entry (`hyps`/`concl` below are
-- exactly `T_9101`'s shape, with no trace of the extra hypothesis).
@[dart_ring_theorem]
theorem T_9116 [Nontrivial R] : P_9101 R → P_9102 R := fun _ ↦ trivial

open Lean in
/--
info: (#[{ propName := `DartLean.Tests.P_9101,
     side := DartLean.DartRuleSide.unspecified,
     negated := false,
     kind := DartLean.DartAtomKind.property }],
 #[{ propName := `DartLean.Tests.P_9102,
     side := DartLean.DartRuleSide.unspecified,
     negated := false,
     kind := DartLean.DartAtomKind.property }])
-/
#guard_msgs in
#eval show CoreM Unit from do
  let entries ← DartLean.extractDartRingTheorems
  let some e := entries.find? (·.name == `DartLean.Tests.T_9116)
    | throwError "T_9116 entry not found"
  logInfo m!"{repr (e.hyps, e.concl)}"

/-! ### Axiom checks

A `module` file exports a `public` theorem as an `axiomInfo` placeholder without its proof, but
`collectAxioms` still sees the real proof, so `sorry` and custom axioms are caught however they
are reached. -/

-- A direct `sorry` is rejected.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9120` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9120 : P_9101 R → P_9102 R := sorry

-- A `sorry` inside a tactic proof is rejected.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9121` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9121 : P_9101 R → P_9102 R := by
  intro _
  sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
theorem localSorry : (1 : Nat) = 2 := sorry

/-- warning: declaration uses `sorry` -/
#guard_msgs in
private theorem privateSorry : (1 : Nat) = 2 := sorry

-- A `sorry` in a same-file helper is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9122` contains `sorry` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9122 : P_9101 R → P_9102 R := fun _ ↦ absurd localSorry (by decide)

-- A `sorry` in a private helper is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9123` contains `sorry` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9123 : P_9101 R → P_9102 R := fun _ ↦ absurd privateSorry (by decide)

-- A `sorry` in a theorem from another module is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9124` contains `sorry` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9124 : P_9101 R → P_9102 R := fun _ ↦ absurd importedSorry (by decide)

-- A `sorry` in a definition from another module is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9125` contains `sorry` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9125 : P_9101 R → P_9102 R := fun _ ↦
  (⟨importedSorryNat, trivial⟩ : ∃ _ : Nat, True).elim fun _ h ↦ h

-- A custom axiom from another module is rejected.
/-- error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9126` uses a disallowed axiom: `DartLean.Tests.testAxiom` -/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9126 : P_9101 R → P_9102 R := fun _ ↦ absurd testAxiom (by decide)

-- The standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are accepted.
@[dart_ring_theorem]
theorem T_9127 : P_9101 R → P_9102 R := fun _ ↦ (Classical.em True).elim id fun h ↦ absurd trivial h

-- Rejected theorems are not recorded; accepted ones are.
open Lean in
/-- info: [DartLean.Tests.T_9127] -/
#guard_msgs in
#eval show CoreM Unit from do
  let names := (← DartLean.extractDartRingTheorems).map (·.name)
  logInfo m!"{names.filter fun n ↦ (List.range' 9120 8).any (n == .str `DartLean.Tests s!"T_{·}")}"

end DartLean.Tests
