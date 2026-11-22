module

public import DartLean.RingProperty
public import DartLean.Slop.ChainConditions.GoldieDimension
public import DartLean.Slop.Socle.Socle
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.Length

@[expose] public section

/-!
# Tests for subset and dimension atoms of `@[dart_ring_theorem]`

See `DartLean/Attributes.lean`. Proofs go through an always-`False` hypothesis (`P_9502`): these
test statement shapes, not ring theory.
-/

namespace DartLean.Tests

@[dart_property]
def P_9501 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9502 : SymmetricRingProperty where
  toPred _R := False
  well_defined _ h := False.elim h
  symmetric h := False.elim h

variable {R : Type*} [Ring R]

/-! ### Accepted shapes -/

-- A subset value.
@[dart_ring_theorem]
theorem T_9501 : P_9502 R → Ring.jacobson R = ⊥ := False.elim

-- A subset stated through a coercion, in hypothesis position.
@[dart_ring_theorem]
theorem T_9502 : P_9502 R ∧ (Ring.jacobson R : Set R) = {0} → P_9501 R := fun _ ↦ trivial

-- A right-handed subset is its own DART id (`SUBSET_7`, the right socle), with no side.
@[dart_ring_theorem]
theorem T_9503 : P_9502 R → Ring.socle Rᵐᵒᵖ = ⊤ := False.elim

-- A dimension on the left (`R`) and on the right (`Rᵐᵒᵖ`).
@[dart_ring_theorem]
theorem T_9504 : P_9502 R → Module.length R R = 1 := False.elim

@[dart_ring_theorem]
theorem T_9505 : P_9502 R → Module.length Rᵐᵒᵖ Rᵐᵒᵖ = 1 := False.elim

-- Both sides of one dimension merge into DART side `1`, like a `.left`/`.right` property pair.
@[dart_ring_theorem]
theorem T_9506 : P_9502 R → Module.length R R = 1 ∧ Module.length Rᵐᵒᵖ Rᵐᵒᵖ = 1 := False.elim

-- Two dimensions equal to each other (`LOG_000545`'s shape).
@[dart_ring_theorem]
theorem T_9507 : P_9502 R → Module.length R R = udim R R := False.elim

-- A negated value, written `≠`.
@[dart_ring_theorem]
theorem T_9508 : P_9502 R ∧ Ring.jacobson R ≠ ⊥ → P_9501 R := fun _ ↦ trivial

-- Two subsets equal to each other, in `Set R`.
@[dart_ring_theorem]
theorem T_9512 : P_9502 R → (Ring.jacobson R : Set R) = Ring.socle R := False.elim

-- A right-side subset in an equation, seen in `R` through `MulOpposite.op ⁻¹'`.
@[dart_ring_theorem]
theorem T_9513 : P_9502 R →
    MulOpposite.op ⁻¹' (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.socle R := False.elim

open Lean in
/--
info: [(DartLean.Tests.T_9501,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.fact false 1 "⊥"], ([DartLean.DartRuleSide.unspecified], false)))),
 (DartLean.Tests.T_9502,
  ([DartLean.DartAtomKind.property, DartLean.DartAtomKind.fact false 1 "{0}"],
   ([DartLean.DartAtomKind.property], ([DartLean.DartRuleSide.unspecified], false)))),
 (DartLean.Tests.T_9503,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.fact false 7 "⊤"], ([DartLean.DartRuleSide.unspecified], false)))),
 (DartLean.Tests.T_9504,
  ([DartLean.DartAtomKind.property], ([DartLean.DartAtomKind.fact true 2 "1"], ([DartLean.DartRuleSide.left], false)))),
 (DartLean.Tests.T_9505,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.fact true 2 "1"], ([DartLean.DartRuleSide.right], false)))),
 (DartLean.Tests.T_9506,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.fact true 2 "1"], ([DartLean.DartRuleSide.leftAndRight], false)))),
 (DartLean.Tests.T_9507,
  ([DartLean.DartAtomKind.property], ([DartLean.DartAtomKind.factEq true 2 6], ([DartLean.DartRuleSide.left], false)))),
 (DartLean.Tests.T_9508,
  ([DartLean.DartAtomKind.property, DartLean.DartAtomKind.fact false 1 "⊥"],
   ([DartLean.DartAtomKind.property], ([DartLean.DartRuleSide.unspecified], true)))),
 (DartLean.Tests.T_9512,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.factEq false 1 8], ([DartLean.DartRuleSide.unspecified], false)))),
 (DartLean.Tests.T_9513,
  ([DartLean.DartAtomKind.property],
   ([DartLean.DartAtomKind.factEq false 7 8], ([DartLean.DartRuleSide.unspecified], false))))]
-/
#guard_msgs in
run_cmd do
  let mine (n : Name) := n.toString.startsWith "DartLean.Tests.T_95"
  logInfo m!"{((← extractDartRingTheorems).filter (mine ·.name)).map fun e ↦
    (e.name, e.hyps.map (repr ·.kind), e.concl.map (repr ·.kind), e.concl.map (repr ·.side),
      (e.hyps ++ e.concl).any (·.negated))}"

/-! ### Rejected shapes -/

-- An equation that isn't about a subset or dimension.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9509` has an equation `2 =
  2` that isn't a subset or dimension of the theorem's ring (a `dartFactSpecs` head applied to `R` or `Rᵐᵒᵖ`)
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9509 : P_9502 R → (2 : ℕ) = 2 := fun _ ↦ rfl

-- A head applied to a ring other than the theorem's.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9510` has an equation `Ring.jacobson (R × R) =
  ⊥` that isn't a subset or dimension of the theorem's ring (a `dartFactSpecs` head applied to `R` or `Rᵐᵒᵖ`)
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9510 : P_9502 R → Ring.jacobson (R × R) = ⊥ := False.elim

-- Two subsets equated as ideals, not in `Set R`.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9514` equates the subsets `Ring.jacobson
  R` and `Ring.socle R` in `Ideal R`, not in `Set R` (coerce them)
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9514 : P_9502 R → Ring.jacobson R = Ring.socle R := False.elim

-- A right-side subset in an equation without `MulOpposite.op ⁻¹'` (here as an image under `unop`)
-- is not a subset of the theorem's ring.
/-- that isn't a subset or dimension of the theorem's ring -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9515 : P_9502 R →
    MulOpposite.unop '' (Ring.socle Rᵐᵒᵖ : Set Rᵐᵒᵖ) = Ring.socle R := False.elim

-- Two dimensions on different sides.
/--
error: @[dart_ring_theorem] declaration `DartLean.Tests.T_9511` equates the dimensions `Module.length R
  R` and `Module.length Rᵐᵒᵖ Rᵐᵒᵖ`, which aren't on the same side
-/
#guard_msgs in
@[dart_ring_theorem]
theorem T_9511 : P_9502 R → Module.length R R = Module.length Rᵐᵒᵖ Rᵐᵒᵖ := False.elim

end DartLean.Tests
