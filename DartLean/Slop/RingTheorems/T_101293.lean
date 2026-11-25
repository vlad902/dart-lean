module

public import DartLean.RingProperties.P_67.Def
public import DartLean.Slop.RingTheorems.T_120
public import DartLean.Slop.RingTheorems.T_101293.BezoutMcCoyCorners

@[expose] public section

namespace DartLean

/-! # `T_101293` — left Bézout, left McCoy, and right ACC annihilator imply Abelian

In a left Bézout ring, a nonzero off-diagonal element `q` at an idempotent `h` gives a
decomposition `q = a b q` through the complement of an idempotent `g` equivalent to `h`.
Transport the new off-diagonal element back to the original left support. The old element
is a right multiple of the new one, and the McCoy fixed-point lemma supplies an element
with zero left product on the old one and nonzero left product on the new one. Iteration gives a strictly
descending chain of principal left annihilators (and a strictly ascending chain of
principal right ideals). Only the principal case of left DCC annihilator is needed.

This is the project's own proof. A search for the stated chain-condition implication
found no literature source.
-/

namespace BezoutMcCoyCorners

variable {R : Type*} [Ring R]

/-- DCC on singleton left annihilators suffices. -/
theorem abelian_of_dcc_principal_left_ann [IsBezout R] (hm : P_156.left R)
    (hd : ∀ f : ℕ → R, (∀ n z, z * f (n + 1) = 0 → z * f n = 0) →
      ∃ n, ∀ z, z * f n = 0 → z * f (n + 1) = 0) : P_40 R := by
  by_contra hn
  obtain ⟨f, hf⟩ := exists_chain hm hn
  obtain ⟨n, hn⟩ := hd f fun n z hz => by
    obtain ⟨c, hc⟩ := (hf n).1
    rw [hc, ← mul_assoc, hz, zero_mul]
  obtain ⟨z, hz, hz'⟩ := (hf n).2
  exact hz' (hn z hz)

end BezoutMcCoyCorners

variable {R : Type*} [Ring R]

/-- Left Bézout and left McCoy with right ACC on annihilators imply Abelian. -/
@[dart_ring_theorem]
theorem T_101293 : P_67.left R ∧ P_156.left R ∧ P_89.right R → P_40 R := by
  rintro ⟨hb, hm, ha⟩
  have : IsBezout R := hb
  have hd := T_120.mp ha
  apply BezoutMcCoyCorners.abelian_of_dcc_principal_left_ann hm
  intro f h
  exact hd (fun n => {z : R | z * f n = 0}) (fun n => ⟨{f n}, by simp⟩) h

/-- Mirror of `T_101293`. -/
theorem T_101293_mirror : P_67.right R ∧ P_156.right R ∧ P_89.left R → P_40 R := by
  rintro ⟨hb, hm, ha⟩
  exact (SymmetricRingProperty.symmetric_iff R P_40).mpr
    (T_101293 (R := Rᵐᵒᵖ) ⟨hb, hm, RingProperty.right_op_of_left R ha⟩)

end DartLean
