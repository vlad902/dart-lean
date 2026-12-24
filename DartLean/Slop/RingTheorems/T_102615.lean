module

public import DartLean.Slop.FPF.FPFRickartQuotient
public import DartLean.Slop.RingTheorems.T_101223
public import DartLean.Slop.RingProperties.P_94.Def
public import DartLean.Slop.RingProperties.P_110.Meta

@[expose] public section

/-! # Left Rickart, right FPF, right Ore rings are right CS

Let `P` project the injective hull `E` of the regular module onto a hull of the right ideal `I`.
Clearing and the right Ore condition give a regular `u` with `v = P(1) u` in `R`. If `1 - g`
generates the left annihilator of `v`, then `P E ∩ R = g R`, so `I` is essential in `g R`.

No published source is known.
-/

namespace DartLean

open FPFRickartQuotient

universe u

variable {R : Type u} [Ring R]

/-- Right Rickart left FPF left Ore rings are left CS. -/
theorem T_102615_mirror : P_72.right R ∧ P_79.left R ∧ P_94.left R → P_110.left R := by
  rintro ⟨h72, h79, ⟨hore⟩⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact P_110_of_isCSRing (isCSRing hι (isRightRickartRing_of_P_72_right h72) h79
    fun a c hc => ⟨hore.oreDenom a ⟨c, hc⟩, (hore.oreDenom a ⟨c, hc⟩).property,
      hore.oreNum a ⟨c, hc⟩, hore.ore_eq a ⟨c, hc⟩⟩)

/-- Left Rickart right FPF right Ore rings are right CS. -/
@[dart_ring_theorem]
theorem T_102615 : P_72.left R ∧ P_79.right R ∧ P_94.right R → P_110.right R :=
  fun ⟨h72, h79, h94⟩ =>
    T_102615_mirror (R := Rᵐᵒᵖ) ⟨RingProperty.right_op_of_left R h72, h79, h94⟩

end DartLean
