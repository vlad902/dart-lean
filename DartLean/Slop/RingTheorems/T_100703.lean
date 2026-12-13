module

public import DartLean.Slop.QuasiFrobenius.DualSubdirectlyIrreducible

@[expose] public section

universe u

namespace DartLean

/-! # `T_100703` — top simple ∧ dual (left) ∧ nilpotent radical ⟹ subdirectly irreducible

**Proof** (`DualSI.P_178_of_P_29_of_P_91_left_of_P_21`, in `DualSubdirectlyIrreducible.lean`).  As
for the nonzero-right-socle version (`P_178_of_P_29_of_P_91_left_of_P_100_right`): in a top
simple left dual ring, `l(J)` lies in every nonzero two-sided ideal
(`r(I)` is a proper ideal, hence inside `J`, and `l(J) ⊆ l(r(I)) = I`).  Here `l(J) ≠ 0` because
`J` is nilpotent: for the least `n` with `Jⁿ = 0` we have `n ≥ 1` (a top simple ring is
nontrivial) and `0 ≠ Jⁿ⁻¹ ⊆ l(J)`.

**Citation.**  None: the proof is this project's own.
-/

/-- **T_100703**: top simple ∧ left dual ∧ nilpotent radical ⟹ subdirectly irreducible. -/
@[dart_ring_theorem]
theorem T_100703 {R : Type u} [Ring R] : P_29 R ∧ P_91.left R ∧ P_21 R → P_178 R :=
  fun ⟨h29, h91, h21⟩ => DualSI.P_178_of_P_29_of_P_91_left_of_P_21 h29 h91 h21

/-- Mirror of **T_100703**: top simple ∧ right dual ∧ nilpotent radical ⟹ subdirectly irreducible. -/
theorem T_100703_right {R : Type u} [Ring R] : P_29 R ∧ P_91.right R ∧ P_21 R → P_178 R :=
  fun ⟨h29, h91, h21⟩ => (SymmetricRingProperty.symmetric_iff R P_178).mpr
    (T_100703 (R := Rᵐᵒᵖ) ⟨P_29.symmetric h29, h91, P_21.symmetric h21⟩)

end DartLean
