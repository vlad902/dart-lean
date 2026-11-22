module

public import DartLean.Slop.QuasiFrobenius.DualSubdirectlyIrreducible

@[expose] public section

universe u

namespace DartLean

/-! # `T_100702` — top simple ∧ dual (left) ∧ nonzero socle (right) ⟹ subdirectly irreducible

**Proof** (`DualSI.P_178_of_P_29_of_P_91_left_of_P_100_right`, in
`DualSubdirectlyIrreducible.lean`).  Let `R ⧸ J` be simple and `R` left dual.
1. A proper two-sided ideal lies in `J` (its image in the simple ring `R ⧸ J` is `0` or all of it,
   and the latter puts a unit into the ideal).
2. For a nonzero two-sided ideal `I`, `r(I)` is a proper two-sided ideal, so `r(I) ⊆ J`, and left
   duality gives `l(J) ⊆ l(r(I)) = I`.
3. A minimal right ideal `K` has `K J = 0` (Nakayama), so `0 ≠ K ⊆ l(J)`.
So `l(J)` is a nonzero two-sided ideal inside every nonzero ideal: `R` is subdirectly irreducible.

**Citation.**  None: the proof is this project's own.  A search of DaRT's
publications for a source of this statement found none.
-/

/-- **T_100702**: top simple ∧ left dual ∧ nonzero right socle ⟹ subdirectly irreducible. -/
@[dart_ring_theorem]
theorem T_100702 {R : Type u} [Ring R] : P_29 R ∧ P_91.left R ∧ P_100.right R → P_178 R :=
  fun ⟨h29, h91, h100⟩ => DualSI.P_178_of_P_29_of_P_91_left_of_P_100_right h29 h91 h100

/-- Mirror of **T_100702**: top simple ∧ right dual ∧ nonzero left socle ⟹ subdirectly irreducible. -/
theorem T_100702_right {R : Type u} [Ring R] : P_29 R ∧ P_91.right R ∧ P_100.left R → P_178 R :=
  fun ⟨h29, h91, h100⟩ => (SymmetricRingProperty.symmetric_iff R P_178).mpr
    (T_100702 (R := Rᵐᵒᵖ) ⟨P_29.symmetric h29, h91, RingProperty.right_op_of_left R h100⟩)

end DartLean
