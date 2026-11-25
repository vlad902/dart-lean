module

public import DartLean.Slop.Injectivity.FISemiNoetherianIZero

@[expose] public section

/-! # `T_101318` — right FI-injective ∧ right semi-Noetherian ⟹ `I₀`

**Proof** (left-handed engine `FISemiNoetherianIZero.p48_of_left_left`, transported through
`Rᵐᵒᵖ`).  For `a ∉ J` the projection frame (`FIIZeroFrame.p48_of_frame`) gives `c ≠ 0` and `v`
with `c v = c`, `v = v² t`, and `y ∈ J` whenever `l(v) ⊆ l(y)` and `c y = 0`; it suffices to show
`v t v = v`.  Here `d := v - v² ∈ J`, and every `w ∈ H := {w ∈ v R | vⁿ w = 0 for some n}` is
`d y` with `y ∈ H` (a geometric-series inverse of `1 - v` on `H`).  So the left ideal generated
by `H` lies in `J` times itself, and vanishes by Nakayama for semi-Noetherian rings
(`SemiNoetherianRadical.eq_bot_of_le_jacobson_mul`, no finite generation needed).  Since
`v - v t v ∈ H`, `v t v = v`, and `z = v t` is a nonzero idempotent in `a R`.

No published source is known.
-/

namespace DartLean

variable {R : Type*} [Ring R]

/-- A right FI-injective, right semi-Noetherian ring is `I₀`. -/
@[dart_ring_theorem]
theorem T_101318 : P_108.right R ∧ P_176.right R → P_48 R := by
  rintro ⟨hfi, hsn⟩
  exact (SymmetricRingProperty.symmetric_iff R P_48).mpr
    (FISemiNoetherianIZero.p48_of_left_left (R := Rᵐᵒᵖ) hfi hsn)

end DartLean
