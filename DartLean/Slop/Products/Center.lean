module

public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.Algebra.Subalgebra.Center

/-! # Center of a product ring

`centerPiRingEquiv`: center(∏ Rᵢ) ≃ ∏ center(Rᵢ); products/MP_10.
-/

@[expose] public section

namespace DartLean

/-- **The center of a (dependent) product ring is the product of the centers of the factors.**

Transport of TauCeti's `TauCeti.centerPiAlgEquiv` (for `ℤ`-algebras) to rings: the carrier
`Subring.center` is definitionally Mathlib's `Subalgebra.center ℤ` (`Subalgebra.center_toSubring`). -/
noncomputable def centerPiRingEquiv {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)] :
    ↥(Subring.center (∀ i, R i)) ≃+* ∀ i, ↥(Subring.center (R i)) :=
  (TauCeti.centerPiAlgEquiv (R := ℤ) (S := R)).toRingEquiv

@[simp]
theorem centerPiRingEquiv_apply_coe {ι : Type*} (R : ι → Type*) [∀ i, Ring (R i)]
    (x : ↥(Subring.center (∀ i, R i))) (i : ι) :
    (centerPiRingEquiv R x i : R i) = (x : ∀ i, R i) i :=
  TauCeti.centerPiAlgEquiv_apply_coe x i

end DartLean
