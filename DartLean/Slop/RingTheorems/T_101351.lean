module

public import DartLean.Slop.FPF.FPFSemiprimeMcCoy

@[expose] public section

universe u

namespace DartLean

/-! # `T_101351` — McCoy (L or R) ∧ semiprime ∧ right FPF ⟹ reduced

DaRT readable: "ring is McCoy on the left or right AND ring is semiprime AND ring is finitely
pseudo-Frobenius on the right ===> ring is reduced".

**Proof** (`DartLean/Slop/FPF/FPFSemiprimeMcCoy.lean`).  Pass to `Rᵐᵒᵖ`, which is semiprime,
left FPF, and McCoy on the side opposite to `R`.  For a semiprime left FPF ring `B`,
`Q = Qˡ_max(B)` is von Neumann regular and every `q ∈ Q` is `c t⁻¹` with `t ∈ B` a unit of `Q`
(Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984), Thm 1.3, mirrored;
`T_100737`).  Clearing denominators of `f` and then of `t⁻¹ g` moves McCoy (either side) from `B`
to `Q` (`FPFSemiprimeMcCoy.isReduced_of_P_156_left`, `…_right`); a regular McCoy ring is reduced
(`T_100216`); so `B ⊆ Q` is reduced.  No published source is known for the McCoy transfer and
the combination.
-/

variable {R : Type u} [Ring R]

/-- **T_101351**: McCoy on the left or right ∧ semiprime ∧ right FPF ⟹ reduced. -/
@[dart_ring_theorem]
theorem T_101351 : (P_156.left R ∨ P_156.right R) ∧ P_11 R ∧ P_79.{u}.right R → P_10 R
  | ⟨.inl h156, h11, h79⟩ =>
    (P_10.symmetric_iff R).mpr
      (FPFSemiprimeMcCoy.isReduced_of_P_156_right (B := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79
        ((RingProperty.left_iff_right_op R).mp h156))
  | ⟨.inr h156, h11, h79⟩ =>
    (P_10.symmetric_iff R).mpr
      (FPFSemiprimeMcCoy.isReduced_of_P_156_left (B := Rᵐᵒᵖ)
        ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h79 h156)

end DartLean
