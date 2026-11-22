module

public import DartLean.RingProperties.P_13.Def
public import DartLean.Slop.RingProperties.P_83.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000046`: a unit regular ring is co-Hopfian (on both sides).

`P_13 R` is unit regularity, `∀ x, ∃ u : Rˣ, x = x * u * x` (a `SymmetricRingProperty`).
`P_83` is co-Hopfian-ness, a plain `RingProperty`, so the conclusion is `P_83.left R`:
`∀ x, (∀ y, y * x = 0 → y = 0) → IsUnit x`.  Since `P_13` is symmetric, instantiating this
theorem at `Rᵐᵒᵖ` gives `P_83.right R` too, which is DART's "on the left and right".

Proof: pick a unit `u` with `x = x * u * x`.  Then `(x * u - 1) * x = x * u * x - x = 0`, so
the vanishing-left-annihilator hypothesis gives `x * u = 1`; multiplying on the right by `u⁻¹`
shows `x = ↑u⁻¹`, which is a unit.
-/
@[dart_ring_theorem]
theorem T_46 : P_13 R → P_83.left R ∧ P_83.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_13, P_83]
  intro hur x hx
  obtain ⟨u, hu⟩ := hur x
  have h1 : (x * (u : R) - 1) * x = 0 := by
    rw [sub_mul, one_mul, ← hu, sub_self]
  have h2 : x * (u : R) = 1 := by
    have := hx _ h1
    rwa [sub_eq_zero] at this
  exact ⟨u⁻¹, Units.inv_eq_of_mul_eq_one_left h2⟩

end DartLean
