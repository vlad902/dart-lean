module

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Order.BourbakiWitt
public import Mathlib.Tactic.ContinuousFunctionalCalculus
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

namespace DartLean

/-! # Arithmetic helpers for `ringKrullDim`

`ringKrullDim` lands in `WithBot ℕ∞`, where the ordered-algebra API is thin: `a + 1 ≤ n + 1`
does not visibly cancel. The one shape needed when reading off a dimension from Mathlib's
`ringKrullDim_quotient_succ_le_of_nonZeroDivisor` (`dim (R ⧸ (f)) + 1 ≤ dim R`) is cancelling
the `+ 1` against a numeral bound. -/

theorem le_one_of_add_one_le_two {a : WithBot ℕ∞} (h : a + 1 ≤ 2) : a ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have h2 : (2 : WithBot ℕ∞) ≤ a := by
    have hs := Order.succ_le_of_lt hc
    rwa [show Order.succ (1 : WithBot ℕ∞) = 2 from rfl] at hs
  have h4 : (3 : WithBot ℕ∞) ≤ 2 :=
    calc (3 : WithBot ℕ∞) = 2 + 1 := by norm_num
      _ ≤ a + 1 := add_le_add_left h2 1
      _ ≤ 2 := h
  norm_num at h4

end DartLean
