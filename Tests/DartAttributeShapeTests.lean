module

public import DartLean.RingProperty
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.SetTheory.Cardinal.Basic

@[expose] public section

/-!
# Statement shapes the `@[dart_*]` attributes reject

See `DartLean/Attributes.lean`. Each declaration below is accepted by Lean but says something other
than what its export would record: a rule over a narrower class than `Ring`, or at one universe; a
subset/dimension atom whose left side merely contains the head; an atom or fact about another
`Ring` structure on the ring; instances resting on `sorry`; a set built from a subring-valued ring.
-/

namespace DartLean.Tests.Shapes

@[dart_property]
def P_9801 : RingProperty where
  toPred R _ := ∀ a b : R, a * b = b * a
  well_defined φ h a b := by simpa using congrArg φ (h (φ.symm a) (φ.symm b))

@[dart_property]
def P_9802 : SymmetricRingProperty where
  toPred _ _ := True
  well_defined _ _ := trivial
  symmetric _ := trivial

@[dart_property]
def P_9804 : RingProperty where
  toPred R _ := ∀ x : R, x * x = 0 → x = 0
  well_defined φ h x hx := by
    have := h (φ.symm x) (by simpa using congrArg φ.symm hx)
    simpa using congrArg φ this

/-! ### `@[dart_ring_theorem]` -/

-- A rule over commutative rings only is not a rule about every ring.
/-- must generalize over `[Ring R]` for its ring variable -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9801 {R : Type*} [CommRing R] : P_9802 R → P_9801.left R :=
  fun _ => mul_comm

-- A rule stated at one universe.
/-- must state its rule for rings in every universe -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9802 {R : Type} [Ring R] : P_9802 R → P_9802 R := id

-- `Cardinal.mk R * 0 = 0` contains the cardinality head but doesn't state the cardinality.
/-- that isn't a subset or dimension of the theorem's ring -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9803 {R : Type*} [Ring R] : P_9802 R → Cardinal.mk R * 0 = 0 := fun _ => mul_zero _

-- The length of a module other than `R` is not `R`'s length.
/-- that isn't a subset or dimension of the theorem's ring -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9804 {R : Type*} [Ring R] : P_9802 R → Module.length R PUnit = 0 := fun _ => by simp

-- An atom about the ring structure transported from `Rᵐᵒᵖ`, not `R`'s own (it would record
-- "right ⟹ left" for what is "right ⟹ right").
/-- isn't a recognized `ring_deduced`-shaped fact -/
#guard_msgs (substring := true) in
@[dart_ring_theorem]
theorem T_9805 {R : Type*} [Ring R] :
    P_9804.right R → @P_9804.left R ((MulOpposite.opEquiv (α := R)).ring) := by
  intro h x hx
  exact congrArg MulOpposite.unop (h (MulOpposite.op x) (congrArg MulOpposite.op hx))

/-! ### `@[dart_ring]`: instances must be sorry-free -/

def R_9801 : Type := Unit
instance : CommRing R_9801 := inferInstanceAs (CommRing PUnit)
/-- warning: declaration uses `sorry` -/
#guard_msgs in
instance : Nontrivial R_9801 := sorry
/-- `Nontrivial` instance: @[dart_ring] declaration -/
#guard_msgs (substring := true) in
attribute [dart_ring] R_9801

-- An empty family, made to look nonempty: every fact about it would hold vacuously.
structure R_9802.Param where
  h : False
/-- warning: declaration uses `sorry` -/
#guard_msgs in
instance : Nonempty R_9802.Param := sorry
def R_9802 (_ : R_9802.Param) : Type := ZMod 2
instance (p : R_9802.Param) : CommRing (R_9802 p) := inferInstanceAs (CommRing (ZMod 2))
instance (p : R_9802.Param) : Nontrivial (R_9802 p) := inferInstanceAs (Nontrivial (ZMod 2))
/-- `Nonempty` instance: @[dart_ring] declaration -/
#guard_msgs (substring := true) in
attribute [dart_ring] R_9802

-- A `sorry` `CommRing` instance would record the ring as commutative.
def R_9803 : Type := ZMod 2
instance : Ring R_9803 := inferInstanceAs (Ring (ZMod 2))
instance : Nontrivial R_9803 := inferInstanceAs (Nontrivial (ZMod 2))
/-- warning: declaration uses `sorry` -/
#guard_msgs in
instance (priority := low) : CommRing R_9803 := sorry
/-- `CommRing` instance: @[dart_ring] declaration -/
#guard_msgs (substring := true) in
attribute [dart_ring] R_9803

/-! ### `@[dart_ring_property]` and `@[dart_ring_fact]` -/

def R_9804 : Type := ZMod 4
instance : CommRing R_9804 := inferInstanceAs (CommRing (ZMod 4))
instance : Nontrivial R_9804 := ⟨⟨(0 : ZMod 4), 1, show (0 : ZMod 4) ≠ 1 by decide⟩⟩
instance : DecidableEq R_9804 := inferInstanceAs (DecidableEq (ZMod 4))
instance : Fintype R_9804 := inferInstanceAs (Fintype (ZMod 4))
attribute [dart_ring] R_9804

/-- `ZMod 4 ≃ ZMod 2 × ZMod 2` as types: transports a reduced ring structure onto `R_9804`. -/
def e4' : ZMod 4 ≃ ZMod 2 × ZMod 2 where
  toFun x := ((x.val % 2 : ℕ), (x.val / 2 : ℕ))
  invFun p := ((p.1.val + 2 * p.2.val : ℕ) : ZMod 4)
  left_inv := by intro x; revert x; decide
  right_inv := by intro x; revert x; decide
def e4 : R_9804 ≃ ZMod 2 × ZMod 2 := e4'

-- True of the transported structure, false of `R_9804`'s own (`2 * 2 = 0` in `ZMod 4`).
/-- for a `Ring` instance on `R_9804` other than the ring's own -/
#guard_msgs (substring := true) in
@[dart_ring_property]
theorem P_9804_left_R_9804 : @P_9804.left R_9804 (e4.ring) := by
  unfold RingProperty.left P_9804; decide +kernel

/-- must state `Cardinal.mk R_9804 = …` -/
#guard_msgs (substring := true) in
@[dart_ring_fact] theorem R_9804_card_eq : Cardinal.mk R_9804 * 0 = 0 := mul_zero _

/-- must state `Module.length R_9804 = …` -/
#guard_msgs (substring := true) in
@[dart_ring_fact] theorem R_9804_length_eq : Module.length R_9804 PUnit = 0 := by simp

-- A subring-valued ring: a set built from it is not the ring.
def R_9805 : Subring ℤ := ⊤
attribute [dart_ring] R_9805
/-- must state `P_9802 R_9805` -/
#guard_msgs (substring := true) in
@[dart_ring_property]
theorem P_9802_R_9805 : P_9802 ↥(R_9805 ⊓ ⊥) := trivial

end DartLean.Tests.Shapes
