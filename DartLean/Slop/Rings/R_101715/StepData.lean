module

public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors
public import Mathlib.GroupTheory.OreLocalization.OreSet
public import Mathlib.RingTheory.SimpleRing.Defs

@[expose] public section

/-! # R_101715: the interface for one step of the absorbing Weyl tower

The tower `ℚ = D₀`, `Bₙ = A₁(Dₙ)`, `Dₙ₊₁ = Frac Bₙ` (left Ore fractions),
`R₀ = ℚ`, `Rₙ = Rₙ₋₁ ⊕ Bₙ yₙ ⊆ Bₙ`, `R = ⋃ Rₙ` is built in `Union.lean` from a `StepData`: for every
characteristic-zero division ring `D`, a ring `B D` containing `D` and an element `y` with the
properties below. `DartLean/Slop/OreExtension/WeylDivisionRing.lean` provides the instance with
`B D = A₁(D) = D[y][z; d/dy]`.
-/

namespace DartLean

namespace R_101715

/-- A bundled division ring of characteristic zero. -/
structure DivRing0 where
  /-- The underlying type. -/
  carrier : Type
  [divisionRing : DivisionRing carrier]
  [charZero : CharZero carrier]

attribute [instance] DivRing0.divisionRing DivRing0.charZero

instance : CoeSort DivRing0 Type := ⟨DivRing0.carrier⟩

/-- The data of one tower step `D ↦ (B D, y)`. -/
structure StepData where
  /-- The simple domain `B D ⊇ D` (in the application, `A₁(D)`). -/
  B : DivRing0 → Type
  [ring : ∀ D : DivRing0, Ring (B D)]
  /-- The inclusion `D → B D`. -/
  ι : ∀ D : DivRing0, D.carrier →+* B D
  /-- The generator `y` of the layer `B D • y`. -/
  y : ∀ D : DivRing0, B D
  isSimpleRing : ∀ D : DivRing0, IsSimpleRing (B D)
  isDomain : ∀ D : DivRing0, IsDomain (B D)
  /-- Left Ore condition (`Mathlib`'s `OreSet`: common left multiples), so `Frac (B D)` exists. -/
  oreSet : ∀ D : DivRing0, OreLocalization.OreSet (nonZeroDivisors (B D))
  charZero : ∀ D : DivRing0, CharZero (B D)
  /-- `y ≠ 0` (otherwise the tower collapses to `ℚ`). -/
  y_ne_zero : ∀ D : DivRing0, y D ≠ 0
  /-- `y` commutes with `D`. -/
  y_comm : ∀ (D : DivRing0) (c : D.carrier), ι D c * y D = y D * ι D c
  /-- No nonzero element of `D` lies in the left ideal `B D • y`. -/
  eq_zero_of_ι_eq_mul_y : ∀ (D : DivRing0) (c : D.carrier) (b : B D), ι D c = b * y D → c = 0

attribute [instance] StepData.ring

end R_101715

end DartLean
