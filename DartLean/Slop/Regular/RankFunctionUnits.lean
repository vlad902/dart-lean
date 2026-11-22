module

public import DartLean.Slop.Regular.RankFunction

@[expose] public section

/-!
# Units of a regular ring with a rank function

In a von Neumann regular ring with a rank function `N` (Goodearl, *Von Neumann Regular Rings*,
ch. 16), the units are exactly the elements of **full rank**: `IsUnit x ↔ N x = 1`.

* `→`: `1 = N (x x⁻¹) ≤ N x ≤ 1`.
* `←`: write `x = x y x`; then `y x` is an idempotent with `N (y x) ≥ N (x y x) = 1`, so
  `N (1 - y x) = 0`, i.e. `y x = 1`, and direct finiteness (`isDedekindFinite`) gives `x y = 1`.
-/

namespace DartLean

namespace PseudoRankFunction

variable {R : Type*} [Ring R]

/-- **Units are the full-rank elements** of a regular ring with a rank function. -/
theorem isUnit_iff_eq_one {N : PseudoRankFunction R} (hN : N.IsRankFunction)
    (hreg : IsVonNeumannRegular R) (x : R) : IsUnit x ↔ N x = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine le_antisymm (N.le_one _) ?_
    calc (1 : ℝ) = N ((u : R) * ↑u⁻¹) := by rw [Units.mul_inv, map_one]
      _ ≤ N u := N.mul_le_left _ _
  · intro hx
    obtain ⟨y, hy⟩ := hreg x
    have hf : IsIdempotentElem (y * x) := by
      change y * x * (y * x) = y * x
      rw [mul_assoc, ← mul_assoc x, ← hy]
    have h1 : 1 ≤ N (y * x) := by
      calc (1 : ℝ) = N x := hx.symm
        _ = N (x * (y * x)) := by rw [← mul_assoc, ← hy]
        _ ≤ N (y * x) := N.mul_le_right _ _
    have h2 := N.add_of_orthogonal hf hf.one_sub (by rw [mul_sub, mul_one, hf.eq, sub_self])
      (by rw [sub_mul, one_mul, hf.eq, sub_self])
    rw [add_sub_cancel, map_one] at h2
    have h3 : N (1 - y * x) = 0 := le_antisymm (by linarith) (N.nonneg _)
    have hyx : y * x = 1 := (sub_eq_zero.mp (hN _ h3)).symm
    have := isDedekindFinite hN
    exact ⟨⟨x, y, mul_eq_one_symm hyx, hyx⟩, rfl⟩

end PseudoRankFunction

end DartLean
