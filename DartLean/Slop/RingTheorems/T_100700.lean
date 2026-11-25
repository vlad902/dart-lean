module

public import DartLean.Slop.Annihilators.McCoyMatrixUnits

@[expose] public section

universe u

namespace DartLean

/-! # `T_100700` — semiprime ∧ Goldie (left) ∧ McCoy (right) ⟹ reduced

It is the cross-side companion of `T_100262` (same-side Goldie and McCoy); together they give
`T_100700_or`: a semiprime left Goldie ring which is McCoy on either side is reduced.

**Proof** (`McCoyMatrix.isReduced_of_P_11_of_P_86_left_of_P_156_right`).  The classical left
quotient ring `Q` is semisimple (Goldie; `GoldieSemiprime.isSemisimpleRing_oreLocalization`).  If `a² = 0 ≠ a`
in `R`, then `Q a = Q ε` for an idempotent `ε = c a`, and with `s₁ = ε c`, `E = a s₁`,
`u = (1 - E) s₁` we have `u E = u`, `E u = 0`, `a u = E ≠ 0`.  So `f = (1 - E) + u t`,
`g = E - u t` satisfy `f g = 0` in `Q[t]` while the coefficients of `f` have no common nonzero
right annihilator in `Q`.  Choose regular `s, w` with `s g = g₀ ∈ R[t]` and
`w f s⁻¹ = f₀ ∈ R[t]`; then `f₀ g₀ = w f g = 0`, and `f₀ r = 0` gives `f (s⁻¹ r) = 0`, so `r = 0`.
Hence `R` is not right McCoy.

**Citation.**  None: the proof is this project's own.  A search of
DaRT's publications for a source of this statement found none.
-/

/-- **T_100700**: semiprime ∧ left Goldie ∧ right McCoy ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_100700 {R : Type u} [Ring R] : P_11 R ∧ P_86.left R ∧ P_156.right R → P_10 R :=
  fun ⟨h11, h86, h156⟩ => McCoyMatrix.isReduced_of_P_11_of_P_86_left_of_P_156_right h11 h86 h156

/-- Mirror of **T_100700**: semiprime ∧ right Goldie ∧ left McCoy ⟹ reduced. -/
theorem T_100700_right {R : Type u} [Ring R] : P_11 R ∧ P_86.right R ∧ P_156.left R → P_10 R :=
  fun ⟨h11, h86, h156⟩ => (SymmetricRingProperty.symmetric_iff R P_10).mpr
    (T_100700 (R := Rᵐᵒᵖ) ⟨P_11.symmetric h11, h86, RingProperty.right_op_of_left R h156⟩)

/-- With `T_100262`: a semiprime left Goldie ring which is left or right McCoy is reduced. -/
theorem T_100700_or {R : Type u} [Ring R] :
    P_11 R ∧ P_86.left R ∧ (P_156.left R ∨ P_156.right R) → P_10 R :=
  fun ⟨h11, h86, hmc⟩ => hmc.elim
    (fun h => isReduced_of_semiprime_of_goldie_of_mcCoy h11 h86 h)
    (fun h => T_100700 ⟨h11, h86, h⟩)

end DartLean
