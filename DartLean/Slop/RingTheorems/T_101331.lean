module

public import DartLean.Slop.Injectivity.FIRightCSContinuous

@[expose] public section

universe u

namespace DartLean

/-! # `T_101331` — left FI-injective ∧ right CS ∧ `I₀` ⟹ left continuous

**Proof** (`FIRightCS.p92_left`).
Left C2 holds in every left P-injective, hence left FI-injective, ring.  For left CS, let `D` be
maximal disjoint from a left ideal `C`.

1. *Aligned envelopes.*  For a nonempty directed family `S` of idempotents (`e ≤ h ↔ h e = e = e h`)
   let `A = ⋃ R e`, `E = ⋃ e R`.  Right CS gives `E ≤ₑ f R`.  FI applied to the projection of
   `A (2f - 1) ⊕ R(1 - f)` onto `R(1 - f)` gives `b` with `x f b = x (1 - f)` on `A`, and
   `g = f + f b (1 - f)` is an idempotent with `g R = f R` and `e ≤ g` for `e ∈ S`.  FI on
   `A ⊕ R(1 - g) ⊕ R y → R y` shows `A ≤ₑ R g`, so `y e = 0` for all `e ∈ S` forces `y g = 0`.
2. *Zorn.*  Hence the idempotents killed by `D` have a maximal element `g`; put `s = 1 - g`, so
   `D ⊆ R s`.  If `D ⊊ R s`, then `R s` meets `C` in some `x ≠ 0`; FI on `D ⊕ R x → R x` gives
   `a = s b s` with `D a = 0`, `x a = x`, so `a ∉ J`.  `I₀` gives an idempotent `0 ≠ d ∈ a R`;
   then `g + d s` is an idempotent killed by `D` strictly above `g`.  So `D = R s` is a summand.

The converse `left continuous ⟹ I₀` holds in every ring. -/

variable {R : Type u} [Ring R]

/-- **T_101331** (DaRT side codes `2, 3, 0 ⟹ 2`): *left FI-injective ∧ right CS ∧ `I₀` ⟹ left
continuous*. -/
@[dart_ring_theorem]
theorem T_101331 : P_108.left R ∧ P_110.right R ∧ P_48 R → P_92.left R :=
  fun ⟨hL, hcs, h48⟩ => FIRightCS.p92_left hL hcs h48

end DartLean
