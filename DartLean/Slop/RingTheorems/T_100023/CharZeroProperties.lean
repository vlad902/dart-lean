module

public import DartLean.RingProperties.P_43.Def
public import DartLean.RingProperties.P_151.Def
public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum.Abs
public import Mathlib.Tactic.NormNum.DivMod
public import Mathlib.Tactic.NormNum.OfScientific
public import Mathlib.Tactic.NormNum.Pow

@[expose] public section

universe u

namespace DartLean

/-! # Characteristic-zero obstructions to `P_43` (finite) and `P_151` (periodic)

Two one-line refutations that between them cover most of the "familiar field" rows of DART's
`PROP_000151` column (`ℚ`, `ℝ`, `ℂ`, the constructibles, the algebraic numbers, `ℚ_2`, `ℚ(x)`,
`*ℝ`), replacing DART's eight *different* per-ring reasons ("contains a copy of the integers",
"contains a copy of the rationals", "no ordered ring can be periodic", …) by the single fact that
all of these rings have characteristic `0`.

⚠ Note the frequently-assumed implication "finite ⟹ periodic" is **false** (`2 : ZMod 4` never
returns: `2 ^ n = 2` fails for all `n > 1`), so `P_151` genuinely needs an argument in each row;
here it is that `2 ^ n = 2` already fails in `ℕ`. -/

/-- A ring of characteristic zero is never **periodic** (DART's `PROP_000151`): the element `2`
satisfies `2 ^ n = 2` only for `n = 1`, because `Nat.cast` is injective and `2 ^ n = 2` fails in
`ℕ` for every `n > 1`. -/
theorem not_P_151_of_charZero (R : Type u) [Ring R] [CharZero R] : ¬ P_151 R := by
  intro h
  obtain ⟨n, hn, heq⟩ := h (2 : R)
  have key : ((2 : ℕ) : R) ^ n = ((2 : ℕ) : R) := by simpa using heq
  rw [← Nat.cast_pow] at key
  have hnat : (2 : ℕ) ^ n = 2 := Nat.cast_injective key
  have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num : 0 < 2) hn
  rw [hnat] at h4
  norm_num at h4

/-- A ring of characteristic zero is never **finite** (DART's `PROP_000043`). -/
theorem not_P_43_of_charZero (R : Type u) [Ring R] [CharZero R] : ¬ P_43 R :=
  not_finite_iff_infinite.mpr (CharZero.infinite R)

end DartLean
