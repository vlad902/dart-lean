module

public import DartLean.Slop.RingProperties.P_83.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000478`: "ring is co-Hopfian on the right ===> ring is Ore ring on the right".

**Handedness.** DART tags both terms with side code `3` ("on the right"), and both `P_83` and
`P_94` are plain (non-symmetric) `RingProperty`s, so a side must be chosen. Per the repo's
left-handed convention both `Def.lean`s already mirror DART's right-handed sentence into their
`.left` slot:

* `P_83.left R` is `∀ x, (∀ y, y * x = 0 → y = 0) → IsUnit x` — the elements with vanishing
  **left** annihilator are units (`P_83`'s docstring says so explicitly).
* `P_94.left R` is `Nonempty (OreLocalization.OreSet (nonZeroDivisors R))`, and Mathlib's
  `OreSet` is the **left** Ore condition (`oreDenom r s * r = oreNum r s * s`).

So we assert the left-handed reading of both, `T_478 : P_83.left R → P_94.left R`; the right-handed
sentence DART literally records is this theorem instantiated at `R := Sᵐᵒᵖ`, done at the call
site.

A pleasant accident makes the handedness immaterial here: Mathlib's `nonZeroDivisors R` is the
**two-sided** set of regular elements (`nonZeroDivisorsLeft ⊓ nonZeroDivisorsRight`), so
membership supplies *both* annihilator conditions. Consequently `P_83.right R` would serve just
as well as `P_83.left R` as the hypothesis, using the other projection of `s.2`.

**Proof idea.** The hypothesis says every regular element of `R` is a unit, so the Ore condition
is degenerate rather than substantive: nothing has to be "moved past" a denominator, because
denominators are already invertible. Concretely `oreDenom r s := 1` and `oreNum r s := r * s⁻¹`
satisfy `1 * r = (r * s⁻¹) * s`, and right cancellation by the unit `s` gives
`ore_right_cancel` with witness `s' = 1`.

In the zero ring everything is a unit and the Ore data is trivial. The rule is
degenerate in the sense above: the conclusion is obtained by making the localization vacuous,
not by an Ore-style common-multiple argument. -/
@[dart_ring_theorem]
theorem T_478 : P_83.left R → P_94.left R := by
  dsimp [P_83, P_94]
  intro h
  have key : ∀ s : nonZeroDivisors R, ∃ t : R, t * (s : R) = 1 ∧ (s : R) * t = 1 := by
    intro s
    obtain ⟨u, hu⟩ := h (s : R) s.property.2
    exact ⟨((u⁻¹ : Rˣ) : R), by rw [← hu]; simp, by rw [← hu]; simp⟩
  choose inv hli hri using key
  exact ⟨{
    ore_right_cancel := fun r₁ r₂ s hs ↦ ⟨1, by
      have : r₁ * (s : R) * inv s = r₂ * (s : R) * inv s := by rw [hs]
      rw [mul_assoc, hri, mul_one, mul_assoc, hri, mul_one] at this
      simpa using this⟩
    oreNum := fun r s ↦ r * inv s
    oreDenom := fun _ _ ↦ 1
    ore_eq := fun r s ↦ by
      change (1 : R) * r = r * inv s * (s : R)
      rw [one_mul, mul_assoc, hli, mul_one] }⟩

end DartLean
