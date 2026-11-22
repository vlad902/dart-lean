module

public import DartLean.RingProperties.P_162.Def

@[expose] public section

universe u

namespace DartLean

/-! # Anti-automorphic rings have no left/right asymmetry

DART justifies `PROP_000162` (*anti-automorphic*, `Nonempty (R ≃+* Rᵐᵒᵖ)`) being **false** for a
number of rings with the one-word reason *"asymmetry"* — e.g. `RING_000073` (Bergman's ring):
*"Has asymmetry: right not left primitive"*.  This file is that reason, once:

an anti-automorphism `ψ : R ≃+* Rᵐᵒᵖ` transports *any* `RingProperty` between `R` and `Rᵐᵒᵖ`, so
`P.left R ↔ P.right R` for every `P`.  A single one-sided property that holds on exactly one side
therefore refutes `P_162`.
-/

/-- **An anti-automorphism collapses `.left` and `.right` for every `RingProperty`.** -/
theorem RingProperty.left_iff_right_of_antiAutomorphic {P : RingProperty.{u}} {R : Type u}
    [Ring R] (h : P_162 R) : P.left R ↔ P.right R := by
  obtain ⟨ψ⟩ := h
  exact ⟨fun hl => P.well_defined ψ hl, fun hr => P.well_defined ψ.symm hr⟩

/-- **A one-sided property holding on exactly one side refutes `PROP_000162`.**  This is DART's
"has asymmetry" reason, verbatim. -/
theorem not_P_162_of_asymmetry {P : RingProperty.{u}} {R : Type u} [Ring R]
    (hright : P.right R) (hleft : ¬ P.left R) : ¬ P_162 R :=
  fun h => hleft ((RingProperty.left_iff_right_of_antiAutomorphic h).mpr hright)

/-- Mirror of `not_P_162_of_asymmetry` with the sides swapped. -/
theorem not_P_162_of_asymmetry' {P : RingProperty.{u}} {R : Type u} [Ring R]
    (hleft : P.left R) (hright : ¬ P.right R) : ¬ P_162 R :=
  fun h => hright ((RingProperty.left_iff_right_of_antiAutomorphic h).mp hleft)

end DartLean
