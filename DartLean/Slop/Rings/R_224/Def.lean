module

public import DartLean.Slop.Rings.R_125.Def
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import Mathlib.Order.Filter.Finite

@[expose] public section

/-! # `RING_000224` — the restricted product over the second Weyl algebra

In the countable product of copies of the classical division ring of fractions, a sequence
belongs to the restricted product when all but finitely many of its entries belong to
the embedded second Weyl algebra.
-/

namespace DartLean

open Filter

namespace R_224

/-- The subring given by the second Weyl algebra inside its division ring of fractions. -/
noncomputable def coefficientRing : Subring R_125.Frac := R_125.toFrac.range

/-- The coefficient ring is canonically isomorphic to the second Weyl algebra. -/
noncomputable def coefficientEquiv : R_125 ≃+* coefficientRing :=
  RingEquiv.ofBijective R_125.toFrac.rangeRestrict
    ⟨fun _ _ h => R_125.toFrac_injective (congrArg Subtype.val h),
      R_125.toFrac.rangeRestrict_surjective⟩

end R_224

/-- The restricted direct product with respect to the second Weyl algebra. -/
@[implicit_reducible]
noncomputable def R_224 :=
  RestrictedProduct (fun _ : ℕ => R_125.Frac) (fun _ => (R_224.coefficientRing : Set _)) cofinite

noncomputable instance : Ring R_224 :=
  inferInstanceAs (Ring (RestrictedProduct (fun _ : ℕ => R_125.Frac)
    (fun _ => (R_224.coefficientRing : Set _)) cofinite))

namespace R_224

/-- Evaluation at one coordinate. -/
noncomputable def eval (i : ℕ) : R_224 →+* R_125.Frac :=
  RestrictedProduct.evalRingHom (fun _ : ℕ => R_125.Frac) i

/-- Every singleton sequence belongs to the restricted product. -/
noncomputable def single (i : ℕ) (d : R_125.Frac) : R_224 :=
  RestrictedProduct.mk (fun j => if j = i then d else 0)
    ((eventually_cofinite_ne i).mono fun _ hj => by simp [hj])

@[simp] theorem eval_single (i j : ℕ) (d : R_125.Frac) :
    eval j (single i d) = if j = i then d else 0 := rfl

@[ext] theorem ext {x y : R_224} (h : ∀ i, eval i x = eval i y) : x = y :=
  RestrictedProduct.ext _ _ h

theorem eval_surjective (i : ℕ) : Function.Surjective (eval i) := fun d =>
  ⟨single i d, by simp⟩

instance : Nontrivial R_224 := (eval_surjective 0).nontrivial

end R_224

attribute [dart_ring] R_224

end DartLean
