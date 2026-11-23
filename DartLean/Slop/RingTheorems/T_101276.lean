module

public import DartLean.Slop.Socle.DuoSocleMirror
public import DartLean.Slop.RingProperties.P_100.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101276` — duo on both sides ∧ nonzero socle (right) ⟹ nonzero socle (left)

**Proof** (`DuoSocle.opIdealOrderIso`).  If `R` is duo on both sides, every left ideal
and every right ideal is two-sided, so the left ideals and the right ideals of `R` are the same
subsets, and `I ↦ op '' I` is an order isomorphism `Ideal R ≃o Ideal Rᵐᵒᵖ`.  An order isomorphism
of ideal lattices carries the socle (the supremum of the atoms) onto the socle
(`DuoSocle.orderIso_socle`), so the left and right socles coincide as sets.  Then the left socle is
the image of the right socle under the order isomorphism, and an order isomorphism reflects `⊥`.

The mirror (left ⟹ right) holds by the same argument.  Duo on one side only does not suffice.
Elementary; no published source is known.
-/

variable {R : Type u} [Ring R]

/-- **T_101276** (matching `T_101276/LOG.yaml`, side codes `2:84 ∧ 3:84 ∧ 3:100 ⟹ 2:100`):
*duo on the left ∧ duo on the right ∧ nonzero socle on the right ⟹ nonzero socle on the left.* -/
@[dart_ring_theorem]
theorem T_101276 : P_84.left R ∧ P_84.right R ∧ P_100.right R → P_100.left R := by
  rintro ⟨hl, hr, h⟩
  exact DuoSocle.socle_ne_bot_of_orderIso (DuoSocle.opIdealOrderIso hl hr).symm h

end DartLean
