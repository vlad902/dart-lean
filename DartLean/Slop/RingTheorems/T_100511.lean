module

public import DartLean.Slop.RingProperties.P_58.Def
public import DartLean.RingProperties.P_57.Def

@[expose] public section

universe u

namespace DartLean

/-! # `T_100511` — an ordered field is not quadratically closed

**No citation.**  In an ordered field squares are `≥ 0` and `-1 < 0`, so `-1` is not a square;
this is the unfolding of the order axioms (and of DaRT's "every element is a square" for
`PROP_000057`).  No pinpoint textbook location was found.

**Strengthening.** None needed: with `LOG_000290` (algebraically closed ⟹ quadratically
closed) the row also gives "ordered ⟹ not algebraically closed", and with `LOG_000302` the
same for Euclidean fields. -/

variable {R : Type u} [Ring R]

/-- **T_100511** (DaRT side codes `0 ⟹ 0`): an ordered field is not quadratically closed. -/
@[dart_ring_theorem]
theorem T_100511 (h : P_58 R) : ¬ P_57 R := by
  obtain ⟨_, lo, hso⟩ := h
  rintro ⟨hf, hsq⟩
  obtain ⟨y, hy⟩ := hsq (-1)
  have h1 : (0 : R) ≤ y * y := mul_self_nonneg y
  have h2 : (-1 : R) < 0 := neg_one_lt_zero
  exact absurd (hy ▸ h1 : (0 : R) ≤ -1) (not_le.mpr h2)

end DartLean
