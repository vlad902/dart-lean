module

public import Mathlib.Algebra.Ring.Pi

/-!
# Factorwise ring homs between Pi types

A small combinator: combine a family of ring homs `A i →+* B i` into a ring
hom `(∀ i, A i) →+* ∀ i, B i`, applied factorwise, together with the fact that it is
injective/surjective as soon as every factor is.  Used by several `RINGRELATION_<n>` proofs about
countable products (`RR_144`, `RR_150`, `RR_153`).
-/

@[expose] public section

namespace DartLean

/-- Combine a family of ring homs into a ring hom on the product types, applied factorwise. -/
def RingHom.piFactorwise {ι : Type*} {A B : ι → Type*} [∀ i, NonAssocSemiring (A i)]
    [∀ i, NonAssocSemiring (B i)] (f : ∀ i, A i →+* B i) : (∀ i, A i) →+* ∀ i, B i where
  toFun x i := f i (x i)
  map_one' := funext fun i => map_one (f i)
  map_mul' _ _ := funext fun i => map_mul (f i) _ _
  map_zero' := funext fun i => map_zero (f i)
  map_add' _ _ := funext fun i => map_add (f i) _ _

@[simp] theorem RingHom.piFactorwise_apply {ι : Type*} {A B : ι → Type*}
    [∀ i, NonAssocSemiring (A i)] [∀ i, NonAssocSemiring (B i)] (f : ∀ i, A i →+* B i)
    (x : ∀ i, A i) (i : ι) : RingHom.piFactorwise f x i = f i (x i) := rfl

theorem RingHom.piFactorwise_surjective {ι : Type*} {A B : ι → Type*}
    [∀ i, NonAssocSemiring (A i)] [∀ i, NonAssocSemiring (B i)] (f : ∀ i, A i →+* B i)
    (hf : ∀ i, Function.Surjective (f i)) : Function.Surjective (RingHom.piFactorwise f) :=
  fun y => ⟨fun i => (hf i (y i)).choose, funext fun i => (hf i (y i)).choose_spec⟩

theorem RingHom.piFactorwise_injective {ι : Type*} {A B : ι → Type*}
    [∀ i, NonAssocSemiring (A i)] [∀ i, NonAssocSemiring (B i)] (f : ∀ i, A i →+* B i)
    (hf : ∀ i, Function.Injective (f i)) : Function.Injective (RingHom.piFactorwise f) :=
  fun _ _ h => funext fun i => hf i (congrFun h i)

end DartLean
