module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.RingProperties.P_46.Def

@[expose] public section

namespace DartLean

variable {R : Type*} [Ring R]

/-- DART `LOG_000034`: von Neumann regular ⟹ π-regular.

`P_14 R` (von Neumann regular) says `∀ x, ∃ y, x = x * y * x`, and `P_46 R` (π-regular) says
`∀ a, ∃ x n, 0 < n ∧ a ^ n * x * a ^ n = a ^ n`. π-regularity is literally the statement that
*some* positive power of each element is von Neumann regular, so von Neumann regularity is the
`n = 1` special case: given `a`, take the regularity witness `y` for `a` itself and `n = 1`,
and `a ^ 1 * y * a ^ 1 = a * y * a = a = a ^ 1`.

With this repo's own elementwise `P_14` and `P_46` the implication is a one-line instantiation.

Both properties are `SymmetricRingProperty`, so there is no sidedness caveat (DART's rule uses
`side = 0` on both `ring_deduced` calls).

One nearby accuracy note, already recorded in `P_46/Def.lean` rather than here: DART's text
for `PROP_000046` omits the positivity constraint on `n`, which would make every ring
π-regular via `n = 0`. `P_46` adds the standard `0 < n`; this theorem is proved against that
(stronger, non-degenerate) reading, so it is not weakened by the fix. -/
@[dart_ring_theorem]
theorem T_34 : P_14 R → P_46 R := by
  dsimp [P_14, P_46]
  intro h a
  obtain ⟨y, hy⟩ := h a
  exact ⟨y, 1, Nat.one_pos, by simpa using hy.symm⟩

end DartLean
