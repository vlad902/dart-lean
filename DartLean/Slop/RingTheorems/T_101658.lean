module

public import DartLean.RingProperties.P_149.Def
public import DartLean.Slop.Injectivity.FIHullUGP
public import DartLean.Slop.Injectivity.FIInjectiveCountable

@[expose] public section

namespace DartLean

/-! # Countable right FI-injective rings are left UGP

The injective hull is directly finite by the cyclic-image counting argument.
Common complements in the hull then give unique generators. No published
source for this rule is known. -/

variable {R : Type*} [Ring R]

/-- Countable left FI-injective rings are right UGP. -/
theorem T_101658_mirror : P_108.left R ∧ P_149 R → P_157.right R := by
  rintro ⟨hfi, hc⟩
  let : Countable R := hc
  obtain ⟨E, _, _, ι, hι⟩ := exists_isInjectiveHull (R := R) R
  exact FIHullUGP.ugp_of_modDF hι (FIInjectiveCountable.modDF_hull hfi hι) hfi

/-- Countable right FI-injective rings are left UGP. -/
@[dart_ring_theorem]
theorem T_101658 : P_108.right R ∧ P_149 R → P_157.left R :=
  fun ⟨hfi, hc⟩ => (RingProperty.left_iff_right_op R).mpr
    (T_101658_mirror ⟨hfi, P_149.symmetric hc⟩)

end DartLean
