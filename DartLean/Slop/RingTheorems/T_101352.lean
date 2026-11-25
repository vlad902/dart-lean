module

public import DartLean.Slop.FPF.FPFSemiprimeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101352` — semiprime ∧ left McCoy ∧ left FPF ⟹ reduced

**Proof** (`DartLean/Slop/FPF/FPFSemiprimeMcCoy.lean`).  For `R` semiprime and left FPF,
`Q = Qˡ_max(R)` is von Neumann regular and every `q ∈ Q` is `c t⁻¹` with `t ∈ R` a unit of `Q`
(Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984), Thm 1.3, mirrored; `T_100737`).
Clearing denominators of `f` and then of `t⁻¹ g` moves McCoy (either side) from `R` to `Q`; a regular
McCoy ring is reduced (`T_100216`); so `R ⊆ Q` is reduced.
No published source is known for the McCoy transfer and the combination.
-/

variable {R : Type u} [Ring R]

/-- **T_101352**: semiprime ∧ left McCoy ∧ left FPF ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_101352 : P_11 R ∧ P_156.left R ∧ P_79.{u}.left R → P_10 R := fun ⟨h11, h156, h79⟩ =>
  FPFSemiprimeMcCoy.isReduced_of_P_156_left h11 h79 h156

/-- Mirror of **T_101352**: semiprime ∧ right McCoy ∧ right FPF ⟹ reduced. -/
theorem T_101352_right : P_11 R ∧ P_156.right R ∧ P_79.{u}.right R → P_10 R :=
  fun ⟨h11, h156, h79⟩ => (P_10.symmetric_iff R).mpr
    (FPFSemiprimeMcCoy.isReduced_of_P_156_left (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79 h156)

end DartLean
