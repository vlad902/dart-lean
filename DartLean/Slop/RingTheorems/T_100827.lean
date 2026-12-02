module

public import DartLean.Slop.Distributive.SerialRightACCP

@[expose] public section

universe u

namespace DartLean

/-! # `T_100827` — left serial ∧ right ACCP ⟹ right semi-Noetherian

**Proof.**  Elementary; no literature source is known.  It generalizes the vanishing argument in `ChainACCP` from left chain rings to left serial
rings.  Let `1 = e₁ + ⋯ + eₙ` with every `R eₖ` uniserial, `J = J(R)`.

1. `R ⧸ J` is semisimple (left serial ⟹ semiperfect, `T_75_of_left`), so a nonzero right ideal
   `N` with `N ≠ N J` has a maximal submodule (`N ⧸ N J` is a nonzero semisimple module).  It
   remains to see that no nonzero right ideal `I` has `I = I J`.
2. Fix `k`.  The elements `b c` with `b ∈ I eₗ` (some `l`) and `c ∈ eₗ J eₖ` are closed under
   addition: two such `c, c'` lie in the uniserial `R eₖ`, so `c = r c'` (say), and
   `b c + b' c' = (b r eₗ' + b') c'`.  Every `n j eₖ` (`n ∈ I`, `j ∈ J`) is `∑ₗ (n eₗ)(eₗ j eₖ)`,
   so `x eₖ` is of this form for every `x ∈ I J = I`.
3. So every nonzero `a ∈ I` with `a = a eₖ` is `b c` with `b = b eₗ ∈ I` and `c ∈ J`.  Right ACCP
   then forces `a = 0`: take `a R` maximal; `a R ⊆ b R` gives `b = a r = b (c r)`, and `1 - c r`
   is a unit, so `b = 0`, whence `a = 0`.  Since `I = ∑ₖ I eₖ`, `I = 0`.

No Nontrivial hypothesis is needed.
-/

variable {R : Type u} [Ring R]

/-- **T_100827** (DaRT side codes `2 ∧ 3 ⟹ 3`): *left serial ∧ right ACCP ⟹ right
semi-Noetherian*. -/
@[dart_ring_theorem]
theorem T_100827 : P_77.left R ∧ P_88.right R → P_176.right R := fun ⟨h77, h88⟩ =>
  SerialRightACCP.P_176_right_of_P_77_left_of_P_88_right h77 h88

/-- The mirror of **T_100827**: *right serial ∧ left ACCP ⟹ left semi-Noetherian*. -/
theorem T_100827_mirror : P_77.right R ∧ P_88.left R → P_176.left R := fun ⟨h77, h88⟩ =>
  (RingProperty.left_iff_right_op R).mpr
    (T_100827 (R := Rᵐᵒᵖ) ⟨h77, RingProperty.right_op_of_left R h88⟩)

end DartLean
