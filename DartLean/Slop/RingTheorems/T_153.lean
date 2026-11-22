module

public import DartLean.Slop.RingProperties.P_97.Def
public import DartLean.Slop.RingProperties.P_22.Def

@[expose] public section

universe u

namespace DartLean

variable {R : Type u} [Ring R]

/-- The left half of DART `LOG_000153`: a ring with **left** T-nilpotent Jacobson radical has
nil Jacobson radical.

The argument is the constant-sequence specialization of T-nilpotence: given `x ∈ Ring.jacobson R`,
feed `P_97` the constant sequence `fun _ => x`. T-nilpotence produces an `n` with
`(List.ofFn (fun _ : Fin (n + 1) => x)).prod = 0`, and that product is literally `x ^ (n + 1)`
(`List.ofFn_const` rewrites the list to `List.replicate (n + 1) x`, and `List.prod_replicate`
turns its product into a power), so `x` is nilpotent. Note the direction in which the products are
taken is irrelevant here, since all the factors are equal. -/
theorem T_153_of_left (h : P_97.left R) : P_22 R := by
  dsimp [P_97, P_22] at h ⊢
  intro x hx
  obtain ⟨n, hn⟩ := h (fun _ => x) (fun _ => hx)
  exact ⟨n + 1, by simpa [List.ofFn_const, List.prod_replicate, pow_succ'] using hn⟩

/-- DART `LOG_000153`: *"ring is T-nilpotent radical on the left or right ===> ring is nil
radical."*

DART records the hypothesis with side code `4` ("on the left or right"), i.e. a genuine
*disjunction* of the two one-sided readings of `PROP_000097` (T-nilpotent radical) — not the `L&R`
conjunction and not a bare two-sided property. `PROP_000097` is `symmetric: false` in DART (left
and right T-nilpotence of the radical are the two sides of the Bass left/right-perfect dichotomy),
so `P_97` is a plain `RingProperty` and the hypothesis is spelled `P_97.left R ∨ P_97.right R`.

The conclusion `PROP_000022` (nil radical) *is* symmetric — `P_22 : SymmetricRingProperty` — which
is what lets the disjunction collapse: the left branch is `T_153_of_left`, and the right branch is
`T_153_of_left` instantiated at `Rᵐᵒᵖ` (`P_97.right R` is by definition `P_97.left Rᵐᵒᵖ`), transported
back along `SymmetricRingProperty.symmetric_iff`. -/
@[dart_ring_theorem]
theorem T_153 : P_97.left R ∨ P_97.right R → P_22 R := by
  rintro (h | h)
  · exact T_153_of_left h
  · exact (SymmetricRingProperty.symmetric_iff R P_22).mpr (T_153_of_left (R := Rᵐᵒᵖ) h)

end DartLean
