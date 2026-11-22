module

public import DartLean.RingProperties.P_32.Def
public import DartLean.RingProperties.P_84.Def


@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000112`: a **left duo** ring is semicommutative.

`P_84.left R` says every left ideal of `R` is two-sided. Given `a b : R` with `a * b = 0` and any
`x : R`, apply this to the principal left ideal `Ideal.span {a} = R * a`: it contains `a`, so
being two-sided it contains `a * x`, i.e. `a * x = s * a` for some `s : R`. Hence
`a * x * b = s * (a * b) = 0`. -/
theorem T_112_of_left (h : P_84.left R) : P_32 R := by
  dsimp [P_84, P_32] at h ⊢
  intro a b hab x
  have hI : (Ideal.span {a}).IsTwoSided := h _
  have hmem : a * x ∈ Ideal.span ({a} : Set R) :=
    Ideal.mul_mem_right x _ (Ideal.subset_span rfl)
  rw [Ideal.mem_span_singleton'] at hmem
  obtain ⟨s, hs⟩ := hmem
  rw [← hs, mul_assoc, hab, mul_zero]

/-- DART `LOG_000112`: *"ring is duo on the left or right ===> ring is semicommutative."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000084` (duo) — not the `L&R` conjunction.
DART marks `PROP_000084` `symmetric: false` (left duo and right duo genuinely differ), so `P_84`
is a plain `RingProperty` and the hypothesis is spelled `P_84.left R ∨ P_84.right R`.

The conclusion `PROP_000032` (semicommutative) *is* symmetric — `P_32 : SymmetricRingProperty` —
which is what lets the disjunction collapse: the left branch is `T_112_of_left`, and the right
branch is `T_112_of_left` instantiated at `Rᵐᵒᵖ` (`P_84.right R` is by definition `P_84.left Rᵐᵒᵖ`),
transported back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T_112 : (P_84.left R ∨ P_84.right R) → P_32 R := by
  rintro (h | h)
  · exact T_112_of_left h
  · exact (P_32.symmetric_iff R).mpr (T_112_of_left (R := Rᵐᵒᵖ) h)

end DartLean
