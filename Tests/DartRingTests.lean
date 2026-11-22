module

public import DartLean.RingProperty
public import DartLean.Ring
public import DartLean.Slop.Socle.Socle
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

/-!
# Tests for the `@[dart_ring]`, `@[dart_ring_property]` and `@[dart_ring_fact]` attributes

See `DartLean/Attributes.lean`. Proofs are `rfl`/`trivial`: these test statement shapes, not ring
theory.
-/

namespace DartLean.Tests

/-! ### `@[dart_ring]` -/

def R_9301 : Type := ZMod 2
instance : CommRing R_9301 := inferInstanceAs (CommRing (ZMod 2))
instance : Nontrivial R_9301 := inferInstanceAs (Nontrivial (ZMod 2))
attribute [dart_ring] R_9301

-- A family, indexed by exactly `R_9302.Param`.
structure R_9302.Param where
  n : ℕ
instance instNonemptyR_9302Param : Nonempty R_9302.Param := ⟨⟨0⟩⟩
def R_9302 (prm : R_9302.Param) : Type := Fin (prm.n + 1) → ZMod 2
instance (prm : R_9302.Param) : CommRing (R_9302 prm) := inferInstanceAs (CommRing (_ → ZMod 2))
instance (prm : R_9302.Param) : Nontrivial (R_9302 prm) :=
  inferInstanceAs (Nontrivial (Fin (prm.n + 1) → ZMod 2))
attribute [dart_ring] R_9302

-- A family sharing another family's parameters, through an `abbrev`.
abbrev R_9303.Param := R_9302.Param
def R_9303 (prm : R_9303.Param) : Type := R_9302 prm
instance (prm : R_9303.Param) : CommRing (R_9303 prm) := inferInstanceAs (CommRing (R_9302 prm))
instance (prm : R_9303.Param) : Nontrivial (R_9303 prm) :=
  inferInstanceAs (Nontrivial (R_9302 prm))
attribute [dart_ring] R_9303

-- A `Subring`, standing for its carrier.
def R_9304 : Subring ℚ := ⊥
attribute [dart_ring] R_9304

-- A trivial ring is rejected.
def R_9305 : Type := Unit
instance : CommRing R_9305 := inferInstanceAs (CommRing PUnit)
/--
error: @[dart_ring] declaration `DartLean.Tests.R_9305` has no `Nontrivial` instance on
  R_9305
-/
#guard_msgs in
attribute [dart_ring] R_9305

-- A family must be indexed by its own `Param`.
def R_9306 (n : ℕ) : Type := ZMod (n + 2)
/--
error: @[dart_ring] family `DartLean.Tests.R_9306` must be indexed by exactly `DartLean.Tests.R_9306.Param`, got
  ℕ
-/
#guard_msgs in
attribute [dart_ring] R_9306

-- A family whose `Param` has no `Nonempty` instance is rejected.
structure R_9309.Param where
  n : ℕ
def R_9309 (prm : R_9309.Param) : Type := Fin (prm.n + 1) → ZMod 2
instance (prm : R_9309.Param) : CommRing (R_9309 prm) := inferInstanceAs (CommRing (_ → ZMod 2))
instance (prm : R_9309.Param) : Nontrivial (R_9309 prm) :=
  inferInstanceAs (Nontrivial (Fin (prm.n + 1) → ZMod 2))
/--
error: @[dart_ring] family `DartLean.Tests.R_9309` has no `Nonempty` instance on `DartLean.Tests.R_9309.Param`
-/
#guard_msgs in
attribute [dart_ring] R_9309

-- Another family's `Param` needs an `abbrev R_<n>.Param` first.
def R_9307 (prm : R_9302.Param) : Type := R_9302 prm
/--
error: @[dart_ring] family `DartLean.Tests.R_9307` must be indexed by exactly `DartLean.Tests.R_9307.Param`, got
  R_9302.Param
-/
#guard_msgs in
attribute [dart_ring] R_9307

-- A declaration not named `R_<n>` is rejected.
def notARing : Type := ZMod 2
/-- error: @[dart_ring] declaration must be named `R_<n>` for a numeral `n`, got `DartLean.Tests.notARing` -/
#guard_msgs in
attribute [dart_ring] notARing

-- A definition containing `sorry` is rejected.
/-- warning: declaration uses `sorry` -/
#guard_msgs in
def R_9308 : Type := sorry
/-- error: @[dart_ring] declaration `DartLean.Tests.R_9308` contains `sorry` -/
#guard_msgs in
attribute [dart_ring] R_9308

/-! ### `@[dart_ring_property]` -/

@[dart_property]
def P_9301 : SymmetricRingProperty where
  toPred _R := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9302 : RingProperty where
  toPred _R := True
  well_defined _ _ := trivial

@[dart_property]
def P_9303 : SymmetricRingProperty where
  toPred _R := False
  well_defined _ h := h
  symmetric h := h

-- Accepted: symmetric, negated, one-sided on either side, family, shared-`Param` family, subring.
@[dart_ring_property] theorem P_9301_R_9301 : P_9301 R_9301 := trivial
@[dart_ring_property] theorem not_P_9303_R_9301 : ¬ P_9303 R_9301 := id
@[dart_ring_property] theorem P_9302_left_R_9301 : P_9302.left R_9301 := trivial
@[dart_ring_property] theorem P_9302_right_R_9301 : P_9302.right R_9301 := trivial
@[dart_ring_property]
theorem P_9301_R_9302 (prm : R_9302.Param) : P_9301 (R_9302 prm) := trivial
@[dart_ring_property]
theorem P_9301_R_9303 (prm : R_9303.Param) : P_9301 (R_9303 prm) := trivial
@[dart_ring_property] theorem P_9301_R_9304 : P_9301 R_9304 := trivial

-- A side of a symmetric property is rejected.
/-- error: @[dart_ring_property] declaration `DartLean.Tests.C1.P_9301_left_R_9301` states a side of the symmetric `DartLean.Tests.P_9301`; state `P_9301 R_9301`, named `P_9301_R_9301` -/
#guard_msgs in
@[dart_ring_property] theorem C1.P_9301_left_R_9301 : P_9301.left R_9301 := trivial

-- A one-sided property needs its side in the name.
/--
error: @[dart_ring_property] declaration `DartLean.Tests.C2.P_9302_R_9301` must state `P_9302 R_9301`, got
  P_9302.left R_9301
-/
#guard_msgs in
@[dart_ring_property] theorem C2.P_9302_R_9301 : P_9302.left R_9301 := trivial

-- Polarity must match the name.
/--
error: @[dart_ring_property] declaration `DartLean.Tests.C3.not_P_9301_R_9301` must state `¬ P_9301 R_9301`, got
  P_9301 R_9301
-/
#guard_msgs in
@[dart_ring_property] theorem C3.not_P_9301_R_9301 : P_9301 R_9301 := trivial

-- The ring must match the name.
/--
error: @[dart_ring_property] declaration `DartLean.Tests.C4.P_9301_R_9301` must state `P_9301 R_9301`, got
  P_9301 ↥R_9304
-/
#guard_msgs in
@[dart_ring_property] theorem C4.P_9301_R_9301 : P_9301 R_9304 := trivial

-- The right side is `.right`, not `.left` of `ᵐᵒᵖ`.
/--
error: @[dart_ring_property] declaration `DartLean.Tests.C5.P_9302_left_R_9301` must state `P_9302.left R_9301`, got
  P_9302.left R_9301ᵐᵒᵖ
-/
#guard_msgs in
@[dart_ring_property] theorem C5.P_9302_left_R_9301 : P_9302.left R_9301ᵐᵒᵖ := trivial

-- A fact about one member of a family is rejected.
/-- error: @[dart_ring_property] declaration `DartLean.Tests.C6.P_9301_R_9302` is about the family `DartLean.Tests.R_9302`, so it must quantify over `prm : DartLean.Tests.R_9302.Param` -/
#guard_msgs in
@[dart_ring_property] theorem C6.P_9301_R_9302 : P_9301 (R_9302 ⟨0⟩) := trivial

-- A shared-`Param` family's facts quantify over its own `Param`.
/--
error: @[dart_ring_property] declaration `DartLean.Tests.C7.P_9301_R_9303` is about the family `DartLean.Tests.R_9303`, so it must quantify over `prm : DartLean.Tests.R_9303.Param`, got
  R_9302.Param
-/
#guard_msgs in
@[dart_ring_property]
theorem C7.P_9301_R_9303 (prm : R_9302.Param) : P_9301 (R_9303 prm) := trivial

-- An untagged ring is rejected.
/-- error: @[dart_ring_property] declaration `DartLean.Tests.C8.P_9301_R_9399` is about `R_9399`, which isn't (yet) a `@[dart_ring]`-tagged declaration in scope -/
#guard_msgs in
@[dart_ring_property] theorem C8.P_9301_R_9399 : P_9301 R_9301 := trivial

/-! ### `@[dart_ring_fact]` -/

-- Accepted: a subset, through a coercion, about `ᵐᵒᵖ`, a dimension on either side, a family, a
-- subring.
@[dart_ring_fact] theorem R_9301_units_eq : units R_9301 = units R_9301 := rfl
@[dart_ring_fact]
theorem R_9301_jacobson_eq : (Ring.jacobson R_9301 : Set R_9301) = Ring.jacobson R_9301 := rfl
@[dart_ring_fact]
theorem R_9301_socle_op_eq : Ring.socle R_9301ᵐᵒᵖ = Ring.socle R_9301ᵐᵒᵖ := rfl
@[dart_ring_fact] theorem R_9301_card_eq : Cardinal.mk R_9301 = Cardinal.mk (ZMod 2) := rfl
@[dart_ring_fact]
theorem R_9301_card_op_eq : Cardinal.mk R_9301ᵐᵒᵖ = Cardinal.mk R_9301ᵐᵒᵖ := rfl
@[dart_ring_fact]
theorem R_9302_card_eq (prm : R_9302.Param) :
    Cardinal.mk (R_9302 prm) = Cardinal.mk (Fin (prm.n + 1) → ZMod 2) := rfl
@[dart_ring_fact] theorem R_9304_units_eq : units R_9304 = units R_9304 := rfl

-- A non-canonical suffix is rejected.
/-- error: @[dart_ring_fact] declaration must be named `R_<n>_<suffix>` for a numeral `n` and a canonical suffix (see `dartFactSpecs`), got `DartLean.Tests.C9.R_9301_cardinalMk_eq` -/
#guard_msgs in
@[dart_ring_fact]
theorem C9.R_9301_cardinalMk_eq : Cardinal.mk R_9301 = Cardinal.mk R_9301 := rfl

-- The head must match the suffix.
/--
error: @[dart_ring_fact] declaration `DartLean.Tests.C10.R_9301_card_eq` must state `Cardinal.mk R_9301 = …`, got
  Nat.card R_9301 = Nat.card R_9301
-/
#guard_msgs in
@[dart_ring_fact] theorem C10.R_9301_card_eq : Nat.card R_9301 = Nat.card R_9301 := rfl

-- A statement about `ᵐᵒᵖ` needs `_op` in the name.
/--
error: @[dart_ring_fact] declaration `DartLean.Tests.C11.R_9301_socle_eq` must state `Ring.socle R_9301 = …`, got
  Ring.socle R_9301ᵐᵒᵖ = Ring.socle R_9301ᵐᵒᵖ
-/
#guard_msgs in
@[dart_ring_fact]
theorem C11.R_9301_socle_eq : Ring.socle R_9301ᵐᵒᵖ = Ring.socle R_9301ᵐᵒᵖ := rfl

-- The ring must match the name.
/--
error: @[dart_ring_fact] declaration `DartLean.Tests.C12.R_9301_units_eq` must state `DartLean.units R_9301 = …`, got
  units ↥R_9304 = units ↥R_9304
-/
#guard_msgs in
@[dart_ring_fact] theorem C12.R_9301_units_eq : units R_9304 = units R_9304 := rfl

-- A statement that isn't an equation is rejected.
/--
error: @[dart_ring_fact] declaration `DartLean.Tests.C13.R_9301_units_eq` must state `DartLean.units R_9301 = …`, got
  units R_9301 ⊆ units R_9301
-/
#guard_msgs in
@[dart_ring_fact] theorem C13.R_9301_units_eq : units R_9301 ⊆ units R_9301 := le_rfl

/-! ### Recorded entries -/

open Lean in
/--
info: [(DartLean.Tests.R_9301, (false, true)),
 (DartLean.Tests.R_9302, (true, true)),
 (DartLean.Tests.R_9303, (true, true)),
 (DartLean.Tests.R_9304, (false, true))]
---
info: [(DartLean.Tests.P_9301_R_9301,
  (DartLean.Tests.R_9301, (DartLean.Tests.P_9301, (DartLean.DartRuleSide.unspecified, true)))),
 (DartLean.Tests.not_P_9303_R_9301,
  (DartLean.Tests.R_9301, (DartLean.Tests.P_9303, (DartLean.DartRuleSide.unspecified, false)))),
 (DartLean.Tests.P_9302_left_R_9301,
  (DartLean.Tests.R_9301, (DartLean.Tests.P_9302, (DartLean.DartRuleSide.left, true)))),
 (DartLean.Tests.P_9302_right_R_9301,
  (DartLean.Tests.R_9301, (DartLean.Tests.P_9302, (DartLean.DartRuleSide.right, true)))),
 (DartLean.Tests.P_9301_R_9302,
  (DartLean.Tests.R_9302, (DartLean.Tests.P_9301, (DartLean.DartRuleSide.unspecified, true)))),
 (DartLean.Tests.P_9301_R_9303,
  (DartLean.Tests.R_9303, (DartLean.Tests.P_9301, (DartLean.DartRuleSide.unspecified, true)))),
 (DartLean.Tests.P_9301_R_9304,
  (DartLean.Tests.R_9304, (DartLean.Tests.P_9301, (DartLean.DartRuleSide.unspecified, true))))]
---
info: [(DartLean.Tests.R_9301_units_eq, (DartLean.Tests.R_9301, (false, (2, (false, units R_9301))))),
 (DartLean.Tests.R_9301_jacobson_eq, (DartLean.Tests.R_9301, (false, (1, (false, ↑(Ring.jacobson R_9301)))))),
 (DartLean.Tests.R_9301_socle_op_eq, (DartLean.Tests.R_9301, (false, (7, (true, Ring.socle R_9301ᵐᵒᵖ))))),
 (DartLean.Tests.R_9301_card_eq, (DartLean.Tests.R_9301, (true, (3, (false, Cardinal.mk (ZMod 2)))))),
 (DartLean.Tests.R_9301_card_op_eq, (DartLean.Tests.R_9301, (true, (3, (true, Cardinal.mk R_9301ᵐᵒᵖ))))),
 (DartLean.Tests.R_9302_card_eq, (DartLean.Tests.R_9302, (true, (3, (false, Cardinal.mk (Fin (prm.n + 1) → ZMod 2)))))),
 (DartLean.Tests.R_9304_units_eq, (DartLean.Tests.R_9304, (false, (2, (false, units ↥R_9304)))))]
-/
#guard_msgs in
run_cmd do
  let mine (n : Name) := (`DartLean.Tests).isPrefixOf n
  logInfo m!"{((← extractDartRings).filter (mine ·.name)).map fun e ↦
    (e.name, e.family, e.commutative)}"
  logInfo m!"{((← extractDartRingProperties).filter (mine ·.name)).map fun e ↦
    (e.name, e.ringName, e.propName, repr e.side, e.holds)}"
  logInfo m!"{((← extractDartRingFacts).filter (mine ·.name)).map fun e ↦
    (e.name, e.ringName, e.isDimension, e.dartId, e.op, e.value)}"

end DartLean.Tests
