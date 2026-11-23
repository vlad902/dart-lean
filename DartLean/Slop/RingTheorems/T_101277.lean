module

public import DartLean.Slop.Socle.DuoSocleMirror
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101277` — duo on both sides ∧ simple socle (right) ⟹ simple socle (left)

**Proof** (`DuoSocle.opIdealOrderIso`).  If `R` is duo on both sides, every left ideal
and every right ideal is two-sided, so the left ideals and the right ideals of `R` are the same
subsets, and `I ↦ op '' I` is an order isomorphism `Ideal R ≃o Ideal Rᵐᵒᵖ`.  An order isomorphism
of ideal lattices carries the socle (the supremum of the atoms) onto the socle
(`DuoSocle.orderIso_socle`), so the left and right socles coincide as sets.  Then the right socle is
an atom of the right-ideal lattice, so its image, the left socle, is an atom of the left-ideal
lattice.

The mirror (left ⟹ right) holds by the same argument.  Duo on one side only does not suffice.
Elementary; no published source is known.
-/

variable {R : Type u} [Ring R]

/-- **T_101277** (matching `T_101277/LOG.yaml`, side codes `2:84 ∧ 3:84 ∧ 3:98 ⟹ 2:98`):
*duo on the left ∧ duo on the right ∧ simple socle on the right ⟹ simple socle on the left.* -/
@[dart_ring_theorem]
theorem T_101277 : P_84.left R ∧ P_84.right R ∧ P_98.right R → P_98.left R := by
  rintro ⟨hl, hr, h⟩
  exact DuoSocle.isSimpleModule_socle_of_orderIso (DuoSocle.opIdealOrderIso hl hr).symm h

end DartLean
