module

public import DartLean.Slop.Distributive.DualSemiperfect
public import DartLean.Slop.RingTheorems.T_230

/-! # A distributive Kasch simple-injective ring is semiperfect

Kasch and simple-injectivity give left duality by `T_230`.
A radical element acting nontrivially on a simple
left ideal would act invertibly there.
Simple-injectivity would extend the inverse, giving an element of `1 + J(R)` annihilating the
simple ideal. Thus the radical acts trivially, and the complementary ideals give the idempotent
lifts. No published source for the exact rule is known.
-/

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_101531 : P_104.left R ∧ P_81.left R ∧ P_107.left R → P_25 R :=
  fun ⟨hd, hkasch, hsi⟩ => DistributiveDual.semiperfect_of_simpleInjective hd (T_230 ⟨hkasch, hsi⟩) hsi

theorem T_101531_right : P_104.right R ∧ P_81.right R ∧ P_107.right R → P_25 R :=
  fun ⟨hd, hkasch, hsi⟩ =>
    (SymmetricRingProperty.symmetric_iff R P_25).mpr
      (T_101531 (R := Rᵐᵒᵖ) ⟨hd, hkasch, hsi⟩)

end DartLean
