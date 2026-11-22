module

public import DartLean.Slop.Injectivity.FIInjectiveIZero

@[expose] public section

universe u

namespace DartLean

/-! # `T_100747` — right FI-injective ∧ ACC on left annihilators ⟹ `I₀`

**Proof** (left-handed, `FIIZero.p48_of_acc`.  No literature
source found: DaRT's publications and the held FI-injective papers were searched).  Let `a ∉ J`.
1. *Shift* (`FISemilocal.exists_shift_of_not_mem`): left FI gives `0 ≠ c ∈ a R` with
   `l(c) = l(c²)`; left P-injectivity (`T_160`) then gives `c = c² x`.  So `c ∈ cⁿ R` for all `n`.
2. *ACC*: `r(c) ⊆ r(c²) ⊆ ⋯` stops at some `n`.  For `e = c x`, `w = e² - e ∈ c R = cⁿ⁺¹ R`
   and `c w = 0`; writing `w = cⁿ⁺¹ y`, `y ∈ r(cⁿ⁺²) = r(cⁿ⁺¹)`, so `w = 0`.
3. `e = e² ∈ c R ⊆ a R` and `c e = c ≠ 0`; then `t e a ∈ R a` (for `e = a t`) is a nonzero
   idempotent.
Only the chains `r(cⁿ)` of right annihilators of powers need to stop.
-/

variable {R : Type u} [Ring R]

/-- **T_100747, left-handed version** (`2:108 ∧ 3:89 ⟹ 0:48`). -/
theorem T_100747_left : P_108.left R ∧ P_89.right R → P_48 R :=
  fun ⟨hL, hacc⟩ => FIIZero.p48_of_acc hL hacc

/-- **T_100747** (matching `T_100747/LOG.yaml`, side codes `3:108 ∧ 2:89 ⟹ 0:48`):
*right FI-injective ∧ ACC on left annihilators ⟹ `I₀`.* -/
@[dart_ring_theorem]
theorem T_100747 : P_108.right R ∧ P_89.left R → P_48 R := by
  rintro ⟨hR, hacc⟩
  exact (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (T_100747_left (R := Rᵐᵒᵖ) ⟨hR, RingProperty.right_op_of_left R hacc⟩)

end DartLean
