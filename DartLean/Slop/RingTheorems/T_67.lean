module

public import DartLean.Slop.RingProperties.P_6.Def
public import DartLean.Slop.RingProperties.P_74.Def

public import Mathlib.RingTheory.Jacobson.Semiprimary

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000067`: a **left** primitive ring is semiprimitive.

If `M` is a faithful simple left `R`-module then `M` is in particular semisimple, so
`IsSemisimpleModule.jacobson_le_annihilator` gives `Ring.jacobson R ≤ Module.annihilator R M`,
and `Module.annihilator_eq_bot.mpr` turns faithfulness into `Module.annihilator R M = ⊥`. -/
theorem T_67_of_left (h : P_74.left R) : P_6 R := by
  dsimp [P_74, P_6] at h ⊢
  obtain ⟨M, _, _, hsimple, hfaithful⟩ := h
  have : IsSimpleModule R M := hsimple
  have : FaithfulSMul R M := hfaithful
  refine le_bot_iff.mp ((IsSemisimpleModule.jacobson_le_annihilator (R := R) (M := M)).trans ?_)
  exact le_of_eq (Module.annihilator_eq_bot.mpr ‹_›)

/-- DART `LOG_000067`: *"ring is primitive on the left or right ===> ring is semiprimitive."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000074` (primitive) — not the `L&R`
conjunction and not a bare two-sided property. `PROP_000074` is `symmetric: false` in DART (left
primitive ≠ right primitive, by Bergman's example), so `P_74` is a plain `RingProperty` and the
hypothesis has to be spelled out as `P_74.left R ∨ P_74.right R`.

The conclusion `PROP_000006` (semiprimitive) *is* symmetric — `P_6 : SymmetricRingProperty` — which
is exactly what makes the disjunctive hypothesis collapse: the left branch is `T_67_of_left`, and
the right branch is `T_67_of_left` instantiated at `Rᵐᵒᵖ` (`P_74.right R` is by definition
`P_74.left Rᵐᵒᵖ`), transported back along `SymmetricRingProperty.symmetric_iff`. Without `P_6`'s
symmetry the right branch would only yield `P_6.right R`. -/
@[dart_ring_theorem]
theorem T_67 : P_74.left R ∨ P_74.right R → P_6 R := by
  rintro (h | h)
  · exact T_67_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P_6).mpr (T_67_of_left (R := Rᵐᵒᵖ) h)

end DartLean
