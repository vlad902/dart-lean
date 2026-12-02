module

public import DartLean.Slop.RingTheorems.T_101479.Interpolation
public import DartLean.Slop.Regular.FIRegularUnitRegular

@[expose] public section

namespace DartLean

/-! # FI-injectivity across sides in semiprime rings with essential socle

Two-sided simple-injectivity makes each minimal ideal part of a simple Artinian
central factor. The essential socle makes the central factors jointly faithful.
FI-injectivity on the socle side then interpolates block projections. The
interpolated projections give regularity and allow extensions on the other
side. Two-sided FI-injectivity and regularity give unit regularity by
FI-injective regular ring cancellation.

No published source for the combined implication is known.
-/

variable {R : Type*} [Ring R]

/-- The left-socle form of the interpolation result. -/
theorem T_101479_left :
    P_11 R ∧ P_108.left R ∧ P_107.right R ∧ P_101.left R → P_108.right R ∧ P_13 R :=
  fun ⟨hs, hi, hm, hS⟩ => by
    obtain ⟨hreg, hFI⟩ := SimpleInjectiveBlocks.regular_and_rightFI hi hm hs hS
    exact ⟨hFI, FIRegularUnitRegular.isUnitRegular hreg hi hFI⟩

/-- Right FI-injectivity, left simple-injectivity and essential right socle imply
left FI-injectivity and unit regularity in a semiprime ring. -/
@[dart_ring_theorem]
theorem T_101479 :
    P_11 R ∧ P_108.right R ∧ P_107.left R ∧ P_101.right R → P_108.left R ∧ P_13 R :=
  fun ⟨hs, hi, hm, hS⟩ => by
    obtain ⟨hFI, hu⟩ := T_101479_left (R := Rᵐᵒᵖ)
      ⟨P_11.symmetric hs, hi, (RingProperty.left_iff_right_op R).mp hm, hS⟩
    exact ⟨(RingProperty.left_iff_right_op R).mpr hFI, (P_13.symmetric_iff R).mpr hu⟩

end DartLean
