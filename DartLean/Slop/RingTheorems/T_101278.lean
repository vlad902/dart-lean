module

public import DartLean.Slop.Socle.DuoSocleMirror
public import DartLean.Slop.RingProperties.P_99.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_101278` — duo on both sides ∧ finitely generated socle (right) ⟹ finitely generated socle (left)

**Proof** (`DuoSocle.opIdealOrderIso`).  If `R` is duo on both sides, every left ideal
and every right ideal is two-sided, so the left ideals and the right ideals of `R` are the same
subsets, and `I ↦ op '' I` is an order isomorphism `Ideal R ≃o Ideal Rᵐᵒᵖ`.  An order isomorphism
of ideal lattices carries the socle (the supremum of the atoms) onto the socle
(`DuoSocle.orderIso_socle`), so the left and right socles coincide as sets.  Then a submodule is
finitely generated iff it is a compact element of the submodule lattice
(`Submodule.fg_iff_compact`), and an order isomorphism preserves compactness.

The mirror (left ⟹ right) holds by the same argument.  Duo on one side only does not suffice.
Elementary; no published source is known.
-/

variable {R : Type u} [Ring R]

/-- **T_101278** (matching `T_101278/LOG.yaml`, side codes `2:84 ∧ 3:84 ∧ 3:99 ⟹ 2:99`):
*duo on the left ∧ duo on the right ∧ finitely generated socle on the right ⟹ finitely generated socle on the left.* -/
@[dart_ring_theorem]
theorem T_101278 : P_84.left R ∧ P_84.right R ∧ P_99.right R → P_99.left R := by
  rintro ⟨hl, hr, h⟩
  exact DuoSocle.socle_fg_of_orderIso (DuoSocle.opIdealOrderIso hl hr).symm h

end DartLean
