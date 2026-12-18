module

public import DartLean.Slop.Injectivity.FIHullUGP
public import DartLean.Slop.Injectivity.BilateralFIHull

@[expose] public section

/-! # Bilateral FI-injective rings are UGP

Bilateral FI-injectivity makes the regular module's injective hull directly
finite. Isomorphic summands of the hull then have a common complement, and
FI-injectivity extends the resulting map between cyclic ideals to a unit
multiplication. The standard endomorphism-ring ingredients are in Nicholson
and Yousif, *Quasi-Frobenius Rings*, Theorem 1.25, and Goodearl, *Von Neumann
Regular Rings*, Corollary 4.4 and Theorem 9.17. No published source is known. -/

namespace DartLean

variable {R : Type*} [Ring R]

/-- Bilateral FI-injectivity implies the right unique generator property. -/
theorem T_102307_mirror : P_108.right R ∧ P_108.left R → P_157.right R := by
  rintro ⟨hFIop, hFI⟩
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact FIHullUGP.ugp_of_modDF hι (BilateralFI.modDF_hull hFI hFIop hι) hFI

/-- Bilateral FI-injectivity implies the left unique generator property. -/
@[dart_ring_theorem]
theorem T_102307 : P_108.left R ∧ P_108.right R → P_157.left R := by
  rintro ⟨hFI, hFIop⟩
  exact (RingProperty.left_iff_right_op R).mpr
    (T_102307_mirror ⟨RingProperty.right_op_of_left R hFI, hFIop⟩)

end DartLean
