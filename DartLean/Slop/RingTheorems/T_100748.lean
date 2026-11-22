module

public import DartLean.Slop.Injectivity.FIInjectiveIZero

@[expose] public section

universe u

namespace DartLean

/-! # `T_100748` — right FI-injective ∧ NI ⟹ `I₀`

**Proof** (left-handed, `FIIZero.p48_of_sq_zero`; simplified.  No
literature source found: DaRT's publications and the held FI-injective papers were searched).
Let `a ∉ J`.
1. *Shift*: as in `T_100747`, left FI and left P-injectivity give `0 ≠ c ∈ a R` with `c = c² x`.
   Put `e = c x`, so `c e = c`.
2. `c (1 - e) = 0`, so `t = (1 - e) c` has `t² = 0`, and `e - e² = (1 - e) e = t x`.  In an NI
   ring `t x` is nilpotent; `f = 1 - (1 - eⁿ)ⁿ` (Mathlib's `isIdempotentElem_one_sub_one_sub_pow_pow`)
   is idempotent, lies in `e R ⊆ a R`, and `c f = c ≠ 0`.
3. Transfer `f = a t'` to the nonzero idempotent `t' f a ∈ R a`.
**Sharpening** (`FIIZero.p48_of_sq_zero`): only "`t² = 0 ⟹ t r` nilpotent for all `r`" is used,
not the full NI condition; no DaRT property expresses it.
-/

variable {R : Type u} [Ring R]

/-- **T_100748, left-handed version** (`2:108 ∧ 0:33 ⟹ 0:48`). -/
theorem T_100748_left : P_108.left R ∧ P_33 R → P_48 R :=
  fun ⟨hL, h33⟩ => FIIZero.p48_of_ni hL h33

/-- **T_100748** (matching `T_100748/LOG.yaml`, side codes `3:108 ∧ 0:33 ⟹ 0:48`):
*right FI-injective ∧ NI ⟹ `I₀`.* -/
@[dart_ring_theorem]
theorem T_100748 : P_108.right R ∧ P_33 R → P_48 R := by
  rintro ⟨hR, h33⟩
  exact (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (T_100748_left (R := Rᵐᵒᵖ) ⟨hR, (SymmetricRingProperty.symmetric_iff R P_33).mp h33⟩)

end DartLean
