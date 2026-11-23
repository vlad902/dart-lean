module

public import DartLean.Slop.Rings.R_30.Subsets
public import DartLean.Slop.RingProperties.P_98.Def

@[expose] public section

namespace DartLean

theorem R_30_mem_socle_op_iff {X : R_30ᵐᵒᵖ} : X ∈ Ring.socle R_30ᵐᵒᵖ ↔ X.unop.fst.1 = 0 := by
  have h := R_30_socle_op_eq
  constructor
  · intro hX
    have : X ∈ (Ring.socle R_30ᵐᵒᵖ : Set R_30ᵐᵒᵖ) := hX
    rw [h] at this
    exact this
  · intro hX
    have : X ∈ ({X : R_30ᵐᵒᵖ | X.unop.fst.1 = 0} : Set R_30ᵐᵒᵖ) := hX
    rw [← h] at this
    exact this

/-- **`RING_000030` has simple left socle (`PROP_000098`).**  DART's reason: *"left socle has
order 2"*.  The left socle is the two-element ideal `[[0, ℤ/(2)], [0, 0]]` (`R_30_socle_eq`), an
atom of the lattice of left ideals. -/
@[dart_ring_property]
theorem P_98_left_R_30 : P_98.left R_30 := by
  have hatom : IsAtom (Ring.socle R_30) := by
    rw [R_30_socle_eq]; exact R_30_isAtom_jacobson
  exact isSimpleModule_iff_isAtom.mpr hatom

end DartLean
