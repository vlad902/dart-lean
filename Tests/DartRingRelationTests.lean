module

public import DartLean.Ring
public import DartLean.Slop.Framework.RingRelation
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Tests for the `@[dart_ring_rel]` attribute

See `DartLean/Attributes.lean`. Proofs are identity or evaluation maps: these test statement
shapes, not ring theory.
-/

namespace DartLean.Tests

def R_9401 : Type := ZMod 2
instance : CommRing R_9401 := inferInstanceAs (CommRing (ZMod 2))
instance : Nontrivial R_9401 := inferInstanceAs (Nontrivial (ZMod 2))
attribute [dart_ring] R_9401

structure R_9402.Param where
  n : ℕ
instance instNonemptyR_9402Param : Nonempty R_9402.Param := ⟨⟨0⟩⟩
def R_9402 (prm : R_9402.Param) : Type := Fin (prm.n + 1) → ZMod 2
instance (prm : R_9402.Param) : CommRing (R_9402 prm) := inferInstanceAs (CommRing (_ → ZMod 2))
instance (prm : R_9402.Param) : Nontrivial (R_9402 prm) :=
  inferInstanceAs (Nontrivial (Fin (prm.n + 1) → ZMod 2))
attribute [dart_ring] R_9402

def R_9403 : Subring ℚ := ⊥
attribute [dart_ring] R_9403

theorem subringOf_self (A : Type*) [Ring A] : SubringOf A A := ⟨RingHom.id A, Function.injective_id⟩

/-! ### Accepted shapes -/

-- Two fixed rings.
@[dart_ring_rel] theorem RR_9401 : SubringOf R_9401 R_9401 := subringOf_self _

-- A family, related to a fixed ring for every member.
@[dart_ring_rel] theorem RR_9402 : ∀ prm : R_9402.Param, ImageOf R_9401 (R_9402 prm) := fun _ =>
  ⟨Pi.evalRingHom _ 0, fun x => ⟨fun _ => x, rfl⟩⟩

-- A family on both sides.
@[dart_ring_rel] theorem RR_9403 : ∀ prm : R_9402.Param, SubringOf (R_9402 prm) (R_9402 prm) :=
  fun _ => subringOf_self _

-- One member of a family.
@[dart_ring_rel] theorem RR_9404 : SubringOf R_9401 (R_9402 ⟨3⟩) :=
  ⟨Pi.constRingHom _ _, fun _ _ h => congrFun h 0⟩

-- A family member alongside the whole family.
@[dart_ring_rel] theorem RR_9405 : ∀ prm : R_9402.Param, SubringOf (R_9402 ⟨0⟩) (R_9402 prm) :=
  fun _ => ⟨Pi.constRingHom _ _ |>.comp (Pi.evalRingHom _ 0), fun x y h => by
    funext i; exact (Fin.fin_one_eq_zero i ▸ congrFun h 0 :)⟩

-- A member computed from the bound parameter.
@[dart_ring_rel] theorem RR_9407 : ∀ prm : R_9402.Param, ImageOf R_9401 (R_9402 ⟨prm.n + 1⟩) :=
  fun _ => ⟨Pi.evalRingHom _ 0, fun x => ⟨fun _ => x, rfl⟩⟩

-- The carrier of a `Subring`.
@[dart_ring_rel] theorem RR_9406 : SubringOf R_9403 R_9403 := subringOf_self _

/-! ### Rejected shapes -/

/-- error: @[dart_ring_rel] declaration must be named `RR_<n>` for a numeral `n`, got `DartLean.Tests.rr_9415` -/
#guard_msgs in
@[dart_ring_rel] theorem rr_9415 : SubringOf R_9401 R_9401 := subringOf_self _

/-- error: @[dart_ring_rel] may only be applied to a `theorem`, `DartLean.Tests.RR_9408` is not one -/
#guard_msgs in
@[dart_ring_rel] def RR_9408 : Prop := SubringOf R_9401 R_9401

/--
error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9409` must state `Rel A B` for a ring relation `Rel` of `RingRelation.lean`, got
  True
-/
#guard_msgs in
@[dart_ring_rel] theorem RR_9409 : True := trivial

-- A ring that isn't `@[dart_ring]`-tagged.
/--
error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9410`: expected a `@[dart_ring]` ring `R_<n>`, a family member `R_<n> t`, or the carrier of a `Subring`-valued `R_<n>`, got
  ZMod 2
-/
#guard_msgs in
@[dart_ring_rel] theorem RR_9410 : SubringOf (ZMod 2) R_9401 := subringOf_self _

-- An opposite ring.
/--
error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9411`: expected a `@[dart_ring]` ring `R_<n>`, a family member `R_<n> t`, or the carrier of a `Subring`-valued `R_<n>`, got
  R_9401ᵐᵒᵖ
-/
#guard_msgs in
@[dart_ring_rel] theorem RR_9411 : SubringOf R_9401ᵐᵒᵖ R_9401ᵐᵒᵖ := subringOf_self _

-- A parameter no side uses.
/-- error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9412` quantifies over a parameter that neither side is stated at -/
#guard_msgs in
@[dart_ring_rel] theorem RR_9412 : ∀ _ : R_9402.Param, SubringOf R_9401 R_9401 :=
  fun _ => subringOf_self _

-- A binder that isn't a family's parameter.
/--
error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9413` may only quantify over the parameter `prm : R_<n>.Param` of a `@[dart_ring]` family, got
  ℕ
-/
#guard_msgs in
@[dart_ring_rel] theorem RR_9413 : ∀ _ : ℕ, SubringOf R_9401 R_9401 := fun _ => subringOf_self _

-- A proof containing `sorry`.
/--
error: @[dart_ring_rel] declaration `DartLean.Tests.RR_9414` contains `sorry`
---
warning: declaration uses `sorry`
-/
#guard_msgs in
@[dart_ring_rel] theorem RR_9414 : SubringOf R_9401 (R_9402 ⟨1⟩) := sorry

/-! ### Recorded entries -/

open Lean in
/--
info: [(DartLean.Tests.RR_9401,
  (SUBRING_OF,
   (DartLean.Tests.R_9401,
    (DartLean.DartRelationSide.fixed, (DartLean.Tests.R_9401, DartLean.DartRelationSide.fixed))))),
 (DartLean.Tests.RR_9402,
  (IMAGE_OF,
   (DartLean.Tests.R_9401,
    (DartLean.DartRelationSide.fixed, (DartLean.Tests.R_9402, DartLean.DartRelationSide.family))))),
 (DartLean.Tests.RR_9403,
  (SUBRING_OF,
   (DartLean.Tests.R_9402,
    (DartLean.DartRelationSide.family, (DartLean.Tests.R_9402, DartLean.DartRelationSide.family))))),
 (DartLean.Tests.RR_9404,
  (SUBRING_OF,
   (DartLean.Tests.R_9401,
    (DartLean.DartRelationSide.fixed, (DartLean.Tests.R_9402, DartLean.DartRelationSide.member))))),
 (DartLean.Tests.RR_9405,
  (SUBRING_OF,
   (DartLean.Tests.R_9402,
    (DartLean.DartRelationSide.member, (DartLean.Tests.R_9402, DartLean.DartRelationSide.family))))),
 (DartLean.Tests.RR_9407,
  (IMAGE_OF,
   (DartLean.Tests.R_9401,
    (DartLean.DartRelationSide.fixed, (DartLean.Tests.R_9402, DartLean.DartRelationSide.member))))),
 (DartLean.Tests.RR_9406,
  (SUBRING_OF,
   (DartLean.Tests.R_9403,
    (DartLean.DartRelationSide.fixed, (DartLean.Tests.R_9403, DartLean.DartRelationSide.fixed)))))]
-/
#guard_msgs in
run_cmd do
  let mine (n : Name) := (`DartLean.Tests).isPrefixOf n
  logInfo m!"{((← extractDartRingRelations).filter (mine ·.name)).map fun e ↦
    (e.name, e.relationType, e.first, repr e.firstSide, e.second, repr e.secondSide)}"

end DartLean.Tests
