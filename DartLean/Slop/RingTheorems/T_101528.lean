module

public import DartLean.Slop.Distributive.DualSemiperfect

/-! # A distributive dual ring with nil radical is semiperfect

Each simple left ideal is two-sided. A nilpotent radical element acts on it by a nilpotent
endomorphism, which must be zero by simplicity. The complementary ideals then yield idempotents
lifting those of the semisimple quotient. No published source for the exact rule is known.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101528 : P_104.left R ∧ P_91.left R ∧ P_22 R → P_25 R :=
  fun ⟨hd, hdual, hnil⟩ => DistributiveDual.semiperfect_of_nil_radical hd hdual hnil

theorem T_101528_right : P_104.right R ∧ P_91.right R ∧ P_22 R → P_25 R :=
  fun ⟨hd, hdual, hnil⟩ =>
    (SymmetricRingProperty.symmetric_iff R P_25).mpr
      (T_101528 (R := Rᵐᵒᵖ) ⟨hd, hdual, P_22.symmetric hnil⟩)

end DartLean
