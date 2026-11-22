module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.Algebra.Star.Basic

@[expose] public section

namespace DartLean

/-! # Involutions on quotients of a free algebra

DART's `PROP_000163` ("involutive") asks for an anti-automorphism `τ` with `τ² = id`, i.e. for a
`StarRing` structure.  For a ring presented by generators and relations, `k⟨x_i⟩/(relations)`, the
standard source of one is **word reversal composed with a relabelling `τ` of the generators**: it
is an anti-automorphism of the free algebra, involutive as soon as `τ` is, and it descends to the
quotient as soon as it preserves the defining relations.

`FreeAlgebraStar.starRing` packages exactly that: given `Rel`, an involutive `τ : ι → ι`, and the
one check that the composite `revHom` (reversal + `τ`, valued in `(RingQuot Rel)ᵐᵒᵖ`) identifies
the two sides of every `Rel`-step, it produces a `StarRing (RingQuot Rel)`.

The reversal itself never has to be built by hand: it is `FreeAlgebra.lift` into the *opposite*
algebra, and `unop`ping an algebra map into `Aᵐᵒᵖ` turns `map_mul` into `star_mul` for free.  Only
involutivity needs an induction, and that induction is generic (it is the one below).
-/

namespace FreeAlgebraStar

variable {k ι : Type*} [CommSemiring k] (Rel : FreeAlgebra k ι → FreeAlgebra k ι → Prop)
  (τ : ι → ι)

/-- Word reversal composed with the relabelling `τ` of the generators, as an algebra map from the
free algebra to the **opposite** of the quotient: `x_i ↦ op (x_{τ i})`. -/
noncomputable def revHom : FreeAlgebra k ι →ₐ[k] (RingQuot Rel)ᵐᵒᵖ :=
  FreeAlgebra.lift k fun i => MulOpposite.op (RingQuot.mkAlgHom k Rel (FreeAlgebra.ι k (τ i)))

@[simp] theorem revHom_ι (i : ι) : revHom Rel τ (FreeAlgebra.ι k i)
    = MulOpposite.op (RingQuot.mkAlgHom k Rel (FreeAlgebra.ι k (τ i))) := by
  simp [revHom, FreeAlgebra.lift_ι_apply]

variable (h : ∀ ⦃a b⦄, Rel a b → revHom Rel τ a = revHom Rel τ b)

/-- The descent of `revHom` to the quotient. -/
noncomputable def starHom : RingQuot Rel →ₐ[k] (RingQuot Rel)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨revHom Rel τ, h⟩

/-- The candidate involution on `RingQuot Rel`. -/
noncomputable def starFun (x : RingQuot Rel) : RingQuot Rel := (starHom Rel τ h x).unop

theorem starFun_mk (z : FreeAlgebra k ι) :
    starFun Rel τ h (RingQuot.mkAlgHom k Rel z) = (revHom Rel τ z).unop := by
  rw [starFun, starHom, RingQuot.liftAlgHom_mkAlgHom_apply]

theorem starFun_add (a b : RingQuot Rel) :
    starFun Rel τ h (a + b) = starFun Rel τ h a + starFun Rel τ h b := by
  simp [starFun]

theorem starFun_mul (a b : RingQuot Rel) :
    starFun Rel τ h (a * b) = starFun Rel τ h b * starFun Rel τ h a := by
  simp [starFun]

theorem starFun_gen (i : ι) : starFun Rel τ h (RingQuot.mkAlgHom k Rel (FreeAlgebra.ι k i))
    = RingQuot.mkAlgHom k Rel (FreeAlgebra.ι k (τ i)) := by
  rw [starFun_mk, revHom_ι, MulOpposite.unop_op]

theorem starFun_algebraMap (r : k) :
    starFun Rel τ h (algebraMap k (RingQuot Rel) r) = algebraMap k (RingQuot Rel) r := by
  rw [starFun, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op]

theorem starFun_involutive (hτ : Function.Involutive τ) :
    Function.Involutive (starFun Rel τ h) := by
  intro x
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective k Rel x
  induction z using FreeAlgebra.induction with
  | grade0 r =>
      rw [AlgHom.commutes, starFun_algebraMap, starFun_algebraMap]
  | grade1 i => rw [starFun_gen, starFun_gen, hτ i]
  | mul p q hp hq =>
      rw [map_mul, starFun_mul, starFun_mul, hp, hq]
  | add p q hp hq =>
      rw [map_add, starFun_add, starFun_add, hp, hq]

/-- Word reversal twisted by an involutive relabelling `τ` of the generators, as a `StarRing`
structure on `k⟨x_i⟩/Rel` — DART's `PROP_000163` for a ring given by generators and relations. -/
@[instance_reducible]
noncomputable def starRing (hτ : Function.Involutive τ) : StarRing (RingQuot Rel) where
  star := starFun Rel τ h
  star_involutive := starFun_involutive Rel τ h hτ
  star_mul := starFun_mul Rel τ h
  star_add := starFun_add Rel τ h

end FreeAlgebraStar

end DartLean
