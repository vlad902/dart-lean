module

public import DartLean.Slop.FPF.FPFSemiprimeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101351` — semiprime ∧ left McCoy ∧ right FPF ⟹ reduced

**Proof** (`DartLean/Slop/FPF/FPFSemiprimeMcCoy.lean`).  Pass to `Rᵐᵒᵖ`, which is semiprime,
left FPF and right McCoy.  For a semiprime left FPF ring `B`, `Q = Qˡ_max(B)` is von Neumann
regular and every `q ∈ Q` is `c t⁻¹` with `t ∈ B` a unit of `Q` (Burgess, *On nonsingular right
FPF rings*, Comm. Algebra 12 (1984), Thm 1.3; `T_100737`).  Right McCoy passes from `B` to `Q`
by clearing denominators, a regular right McCoy ring is reduced (`T_100216`), so `B ⊆ Q` is
reduced.  No published source is known for the combination.
-/

variable {R : Type u} [Ring R]

/-- **T_101351**: semiprime ∧ left McCoy ∧ right FPF ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_101351 : P_11 R ∧ P_156.left R ∧ P_79.{u}.right R → P_10 R := fun ⟨h11, h156, h79⟩ =>
  (P_10.symmetric_iff R).mpr
    (FPFSemiprimeMcCoy.isReduced_of_P_156_right (B := Rᵐᵒᵖ)
      ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79
      ((RingProperty.left_iff_right_op R).mp h156))

/-- Mirror of **T_101351**: semiprime ∧ right McCoy ∧ left FPF ⟹ reduced. -/
theorem T_101351_right : P_11 R ∧ P_156.right R ∧ P_79.{u}.left R → P_10 R :=
  fun ⟨h11, h156, h79⟩ => FPFSemiprimeMcCoy.isReduced_of_P_156_right h11 h79 h156

end DartLean
