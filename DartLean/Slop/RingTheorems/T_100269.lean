module

public import DartLean.RingProperties.P_3.Def
public import DartLean.RingProperties.P_54.Def
public import DartLean.RingProperties.P_152.Def
public import DartLean.Slop.RingProperties.P_38.Def
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.SetTheory.Cardinal.Order

@[expose] public section

universe u

namespace DartLean

/-! # `T_100269` — a directly irreducible Boolean ring is `𝔽₂`

**Citation** (`T_100269/CITE.yaml`): F. W. Anderson and K. R. Fuller, *Rings and Categories of
Modules*, 2nd ed., GTM 13, Springer (1992), Exercise 1.13(3): a simple Boolean ring is `ℤ/2ℤ`.

**Generalization.**  The entry assumes *simple* (`P_3`); the theorem `T_100269` assumes only
*directly irreducible* (`P_38`: the only central idempotents are `0` and `1`), which every simple
ring is.  In a Boolean ring every element is a central idempotent, so it is `0` or `1`.  `Nontrivial
R` is assumed (DaRT's rings are nontrivial; the zero ring is directly irreducible in the Lean
definition).  The entry's form is `T_100269_simple`. -/

variable {R : Type u} [Ring R]

/-- In a Boolean ring every element commutes with every other. -/
theorem boolean_mul_comm (h : P_152 R) (x y : R) : x * y = y * x := by
  have hb : ∀ a : R, a * a = a := fun a => h a
  have h2 : ∀ a : R, a + a = 0 := fun a => by
    have := hb (a + a)
    rw [add_mul, mul_add, hb] at this
    exact add_eq_left.mp this
  have hxy : x * y + y * x = 0 := by
    have := hb (x + y)
    rw [add_mul, mul_add, mul_add, hb, hb] at this
    have e : x + x * y + (y * x + y) = x + y + (x * y + y * x) := by abel
    rw [e] at this
    exact add_eq_left.mp this
  have := h2 (y * x)
  calc x * y = x * y + y * x - y * x := by abel
    _ = y * x := by rw [hxy, zero_sub, neg_eq_iff_add_eq_zero, this]

/-- **Generalized T_100269**: a nontrivial directly irreducible Boolean ring is a field with two
elements. -/
@[dart_ring_theorem]
theorem T_100269 [Nontrivial R] : P_152 R ∧ P_38 R → P_54 R ∧ Cardinal.mk R = 2 := by
  rintro ⟨hb, hdi⟩
  have h01 : ∀ x : R, x = 0 ∨ x = 1 := fun x =>
    hdi x (hb x) fun y => boolean_mul_comm hb x y
  refine ⟨?_, ?_⟩
  · change IsField R
    refine ⟨exists_pair_ne R, fun x y => boolean_mul_comm hb x y, fun {a} ha => ?_⟩
    rcases h01 a with rfl | rfl
    · exact absurd rfl ha
    · exact ⟨1, one_mul 1⟩
  · classical
    have e : R ≃ Bool :=
      { toFun := fun x => decide (x = 1)
        invFun := fun b => if b then 1 else 0
        left_inv := fun x => by rcases h01 x with rfl | rfl <;> simp
        right_inv := fun b => by cases b <;> simp }
    have : Fintype R := Fintype.ofEquiv Bool e.symm
    rw [Cardinal.mk_fintype, Fintype.card_congr e]
    simp

/-- **T_100269** as stated in the entry (simple instead of directly irreducible). -/
theorem T_100269_simple [Nontrivial R] : P_152 R ∧ P_3 R → P_54 R ∧ Cardinal.mk R = 2 := by
  rintro ⟨hb, hs⟩
  refine T_100269 ⟨hb, fun e he hc => ?_⟩
  have : IsSimpleRing R := hs
  let _ := (IsSimpleRing.isField_center R).toField
  let x : Subring.center R := ⟨e, Subring.mem_center_iff.mpr fun y => (hc y).symm⟩
  have hx : IsIdempotentElem x := Subtype.ext he
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hx with h | h
  · exact Or.inl (congrArg Subtype.val h)
  · exact Or.inr (congrArg Subtype.val h)

end DartLean
