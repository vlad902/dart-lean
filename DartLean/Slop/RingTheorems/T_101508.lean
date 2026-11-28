module

public import DartLean.Slop.Injectivity.FICentralQuotientUGP
public import DartLean.Slop.Radicals.NITwoPrimal

@[expose] public section

namespace DartLean

/-! # Left FI-injective NI rings have right UGP

NI allows cyclic FI projections to be corrected to idempotents while preserving their
action on the generator and on the maximal disjoint left ideal. The off-diagonal products
of an idempotent are square-zero, and NI puts them in the radical. Thus the corrected
projections have central residues and give a unit multiplier.

The stronger algebraic criterion used below asks only that square-zero elements generate
nil right ideals. No published source for the full
implication is known; it uses the direct proof here.
-/

universe u

variable {R : Type u} [Ring R]

/-- If square-zero elements generate nil right ideals in a left FI-injective ring, then
the ring has right UGP. -/
theorem FICentralQuotientUGP.p157_right_of_sq_zero (hfi : P_108.left R)
    (hsq : ∀ t r : R, t * t = 0 → IsNilpotent (t * r)) : P_157.right R := by
  refine FICentralQuotientUGP.p157_right hfi fun b => ?_
  obtain ⟨K, c, hK, hcK, hbc⟩ := FIAbelianUGP.exists_setup hfi b
  obtain ⟨e, he, hbe, heK⟩ := FIAbelianUGP.idem_of_sq_zero hfi hsq hK hcK hbc
  refine ⟨K, e, hK, heK, hbe, he.map _, FICentralQuotientUGP.commute_map_of_sq_zero ?_ he⟩
  intro x hx
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  exact fun r => (NITwoPrimal.isNilpotent_mul_swap (hsq x r hx)).isUnit_one_add

/-- Left FI-injectivity and NI imply the right unique generator property. -/
@[dart_ring_theorem]
theorem T_101508 : P_108.left R ∧ P_33 R → P_157.right R := fun ⟨hfi, hni⟩ =>
  FICentralQuotientUGP.p157_right_of_sq_zero hfi fun t r ht =>
    hni.2.2 t r ⟨2, by rw [pow_two, ht]⟩

/-- The opposite-ring form of the NI unique-generator theorem. -/
theorem T_101508_mirror : P_108.right R ∧ P_33 R → P_157.left R := fun ⟨hfi, hni⟩ =>
  (RingProperty.left_iff_right_op R).mpr (T_101508 (R := Rᵐᵒᵖ) ⟨hfi, P_33.symmetric hni⟩)

end DartLean
