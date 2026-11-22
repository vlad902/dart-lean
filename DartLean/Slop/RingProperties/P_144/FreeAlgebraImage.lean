module

public import DartLean.Slop.Framework.RingRelation
public import DartLean.Slop.RingTheorems.T_370
public import DartLean.Slop.RingTheorems.T_496
public import Mathlib.Algebra.Star.Free

@[expose] public section

universe u

namespace DartLean

/-! # Every ring is a quotient of a free `ℤ`-algebra

`FreeAlgebra ℤ A ↠ A` (`FreeAlgebra.lift ℤ id`) exhibits any ring `A` as an image of a free
`ℤ`-algebra.  Free algebras over `ℤ` are domains carrying the word-reversal involution, so every
property that holds on them — involutive (`P_163`), anti-isomorphic to the opposite (`P_162`),
abelian and hence compressible (`P_144`) — fails `MP_4` as soon as *some* ring lacks it. -/

/-- **Any ring is an image of the free `ℤ`-algebra on its underlying set.** -/
theorem imageOf_freeAlgebraInt (A : Type u) [Ring A] : ImageOf A (FreeAlgebra ℤ A) :=
  ⟨(FreeAlgebra.lift ℤ (id : A → A)).toRingHom,
    fun a => ⟨FreeAlgebra.ι ℤ a, by simp⟩⟩

variable (X : Type u)

/-- A free algebra over a commutative ring is involutive: word reversal (Mathlib's
`StarRing (FreeAlgebra R X)`). -/
theorem P_163_freeAlgebraInt : P_163 (FreeAlgebra ℤ X) := ⟨inferInstance⟩

/-- A free algebra is anti-isomorphic to itself (`T_496`: involutive ⟹ `R ≅ Rᵐᵒᵖ`). -/
theorem P_162_freeAlgebraInt : P_162 (FreeAlgebra ℤ X) := T_496 (P_163_freeAlgebraInt X)

/-- `ℤ⟨X⟩` is a domain, so its only idempotents are `0` and `1`: it is abelian (`P_40`). -/
theorem P_40_freeAlgebraInt : P_40 (FreeAlgebra ℤ X) := by
  intro e he x
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl <;> simp

/-- `ℤ⟨X⟩` is compressible (`T_370`: abelian ⟹ compressible). -/
theorem P_144_freeAlgebraInt : P_144 (FreeAlgebra ℤ X) := T_370 (P_40_freeAlgebraInt X)

end DartLean
