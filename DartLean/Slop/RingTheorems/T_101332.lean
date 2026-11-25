module

public import DartLean.Slop.Injectivity.FIRightCSContinuous

@[expose] public section

universe u

namespace DartLean

/-! # `T_101332` — left FI-injective ∧ right CS ∧ right co-Hopfian ⟹ left continuous

**Proof** (`FIRightCS.p48_of_P_83_right`, then `T_101331`).  It
suffices to prove `I₀`.  Let `a ∉ J`.  The FI regular shift gives
`c ∈ a R` with `c ∉ J` and `c² x = c`; put `z = c x ∈ a R`, so `c (1 - z) = 0`.  Suppose `a R`
contains no nonzero idempotent.  Let `f R` be the right CS envelope of `(1 - z) R` and
`k = 1 - f`.  Then `k (1 - z) = 0`, so `k z = k` and `z k ∈ a R` is idempotent, hence `0`; so
`k = k z k = 0`.  Thus `(1 - z) R ⊆ r(c)` is an essential right ideal.  For any `r`, if
`(1 + r c) y = 0` with `y ≠ 0`, pick `y t ≠ 0` in `(1 - z) R`; then `y t = -r c y t = 0`.  So
`1 + r c` has zero right annihilator and is a unit by right co-Hopficity, i.e. `c ∈ J`: a
contradiction.

The argument only uses the consequence `Z(R_R) ⊆ J` of right co-Hopficity.
-/

variable {R : Type u} [Ring R]

/-- **T_101332** (DaRT side codes `2, 3, 3 ⟹ 2`): *left FI-injective ∧ right CS ∧ right
co-Hopfian ⟹ left continuous*. -/
@[dart_ring_theorem]
theorem T_101332 : P_108.left R ∧ P_110.right R ∧ P_83.right R → P_92.left R :=
  fun ⟨hL, hcs, h83⟩ => FIRightCS.p92_left hL hcs (FIRightCS.p48_of_P_83_right hL hcs h83)

end DartLean
