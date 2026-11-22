module

public import DartLean.Slop.Localization.OreOfRegularUnits
public import DartLean.Slop.RingProperties.P_46.Def

@[expose] public section

namespace DartLean

/-! # `T_100373` — a π-regular ring is left and right Ore

It generalizes DaRT's `LOG_000036` (von Neumann regular ⟹ Ore, `T_36`).

**Proof.** For regular `s` write `sⁿ x sⁿ = sⁿ` with `n > 0`. The power `sⁿ` is regular, so
`sⁿ (1 - x sⁿ) = 0` gives `x sⁿ = 1`, and a regular element with a one-sided inverse is a unit.
Hence `sⁿ`, and therefore `s`, is a unit, and `P_94_left_right_of_forall_isUnit` applies.

The statement is exactly the entry (no strengthening). -/

variable {R : Type*} [Ring R]

@[dart_ring_theorem]
theorem T_100373 : P_46 R → P_94.left R ∧ P_94.right R := by
  intro h
  refine P_94_left_right_of_forall_isUnit fun s hs => ?_
  obtain ⟨x, n, hn, hx⟩ := h s
  have hsn : s ^ n ∈ nonZeroDivisors R := pow_mem hs n
  have h0 : s ^ n * (x * s ^ n - 1) = 0 := by
    rw [mul_sub, ← mul_assoc, hx, mul_one, sub_self]
  have hxs : x * s ^ n = 1 := sub_eq_zero.mp ((mem_nonZeroDivisors_iff.mp hsn).1 _ h0)
  exact (isUnit_pow_iff hn.ne').mp (isUnit_of_mul_eq_one_of_mem_nonZeroDivisors hsn hxs)

end DartLean
