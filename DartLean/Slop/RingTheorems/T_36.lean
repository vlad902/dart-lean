module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_94.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART's `LOG_000036`: von Neumann regular ⟹ Ore ring (on the left and the right).

The classical argument: in a von Neumann regular ring every *regular* element (a two-sided
non-zero-divisor, which is exactly what Mathlib's `nonZeroDivisors` is —
`nonZeroDivisorsLeft ⊓ nonZeroDivisorsRight`) is already a unit.  Indeed if `s = s * y * s` then
`(1 - s * y) * s = 0` gives `s * y = 1` by right cancellation and `s * (1 - y * s) = 0` gives
`y * s = 1` by left cancellation.  Hence `R` is its own classical ring of quotients and
`nonZeroDivisors R` is trivially an Ore set: `oreDenom := 1`, `oreNum r s := r * s⁻¹`.

The two-sidedness of `nonZeroDivisors` is essential here: with only the one-sided condition the
statement would be false (`End_k V` for an infinite-dimensional `V` is von Neumann regular, and a
surjective-but-not-injective endomorphism is cancellable on one side while the Ore condition fails
for it).

`P_94` is a plain `RingProperty`, so this is the left-handed reading `P_94.left`.  DART's conclusion
is two-sided; the right-handed half follows for free by instantiating at `Rᵐᵒᵖ`. -/
@[dart_ring_theorem]
theorem T_36 : P_14 R → P_94.left R ∧ P_94.right R := by
  refine SymmetricRingProperty.imp_left_and_right (fun R _ ↦ ?_)
  dsimp [P_14, P_94]
  intro h
  choose y hy using h
  -- Every non-zero-divisor `s` is a unit with inverse `y s`; only `y s * s = 1` is needed below
  -- (the companion `s * y s = 1` comes from `(1 - s * y s) * s = 0` and right cancellation).
  have hleft : ∀ s : R, s ∈ nonZeroDivisors R → y s * s = 1 := by
    intro s hs
    have h0 : s * (1 - y s * s) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc]
      exact sub_eq_zero_of_eq (hy s)
    exact (sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hs).1 _ h0)).symm
  refine ⟨{
    ore_right_cancel := fun r₁ r₂ s hr => ⟨1, ?_⟩
    oreNum := fun r s => r * y s
    oreDenom := fun _ _ => 1
    ore_eq := fun r s => ?_ }⟩
  · have h0 : (r₁ - r₂) * (s : R) = 0 := by rw [sub_mul, hr, sub_self]
    rw [OneMemClass.coe_one, one_mul, one_mul]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp s.property).2 _ h0)
  · rw [OneMemClass.coe_one, one_mul, mul_assoc, hleft s s.property, mul_one]

end DartLean
