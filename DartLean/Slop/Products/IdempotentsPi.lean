module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Algebra.Ring.Subring.Defs
public import Mathlib.Data.Finset.Attr

/-! # Idempotents of products of domains

`isIdempotentElem_iff_of_noZeroDivisors` and `isIdempotentElem_pi_iff` describe idempotents of
rings without zero divisors and of their products, `isIdempotentElem_subring_iff` transfers
idempotents to subrings, and `isIdempotentElem_subring_pi_iff` combines both.
-/

@[expose] public section

namespace DartLean

/-- In a ring without zero divisors the idempotents are `0` and `1`. -/
theorem isIdempotentElem_iff_of_noZeroDivisors {A : Type*} [Ring A] [NoZeroDivisors A] {a : A} :
    IsIdempotentElem a ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro h
    have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, h.eq, sub_self]
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

/-- Idempotents of a product of rings without zero divisors are the `0/1` families. -/
theorem isIdempotentElem_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, NoZeroDivisors (A i)] {f : ∀ i, A i} :
    IsIdempotentElem f ↔ ∀ i, f i = 0 ∨ f i = 1 := by
  constructor
  · intro h i
    exact isIdempotentElem_iff_of_noZeroDivisors.mp (by
      have := congrFun h i
      exact this)
  · intro h
    funext i
    exact (isIdempotentElem_iff_of_noZeroDivisors.mpr (h i)).eq

/-- Idempotents of a subring correspond to idempotents of the ambient ring. -/
theorem isIdempotentElem_subring_iff {A : Type*} [Ring A] (S : Subring A) {x : S} :
    IsIdempotentElem x ↔ IsIdempotentElem (x : A) := by
  rw [IsIdempotentElem, IsIdempotentElem, ← Subring.coe_mul]
  exact ⟨fun h => by rw [h], fun h => Subtype.ext h⟩

/-- Idempotents of a subring of a product of rings without zero divisors. -/
theorem isIdempotentElem_subring_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, Ring (A i)]
    [∀ i, NoZeroDivisors (A i)] (S : Subring (∀ i, A i)) {x : S} :
    IsIdempotentElem x ↔ ∀ i, (x : ∀ i, A i) i = 0 ∨ (x : ∀ i, A i) i = 1 :=
  (isIdempotentElem_subring_iff S).trans isIdempotentElem_pi_iff

end DartLean
