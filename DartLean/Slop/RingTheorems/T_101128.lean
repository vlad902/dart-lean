module

public import DartLean.Slop.FPF.FPFHereditaryNoetherian

@[expose] public section

universe u

namespace DartLean

/-! # `T_101128` — a semiprime, left hereditary, right FPF ring is left Noetherian

**Source.**  This project's own proof; a search of the held FPF literature (Faith–Page, *FPF Ring
Theory* (1984), which has the Noetherian prime case only; Burgess 1984; Kobayashi 1985; Page 1982)
found no statement of it.

**Proof** (`DartLean/Slop/FPF/FPFHereditaryNoetherian.lean`).  Let `Q = Qʳ_max(R)`.
1. By Burgess, *On nonsingular right FPF rings*, Comm. Algebra 12 (1984), Thm 1.3 (T_100737,
   `FPFSemiprimeOre.exists_isRightDenom_mul_eq_one`), every `q ∈ Q` is `t⁻¹ b` with `t ∈ R` a unit
   of `Q`: `Q` is a classical left ring of fractions of `R`.
2. `R` is right nonsingular, so `Q` is von Neumann regular and right self-injective (Johnson–Utumi),
   hence right CS and Baer.
3. `Q` is left hereditary (`LeftFractions.P_70_left`): for a left ideal `K` of `Q`, a dual basis
   `(x, fₓ)` of `L = K ∩ R` gives the dual basis `k ↦ t⁻¹ fₓ(b)` (`t k = b`) of `K`; the left Ore
   condition makes it well defined and `Q`-linear.
4. Left hereditary ∧ Baer ⟹ orthogonally finite (Osofsky's lemma, T_100227); a regular orthogonally
   finite ring is left Noetherian.
5. Clearing denominators, an infinite independent family of nonzero left ideals of `R` would give
   a strictly ascending chain of left ideals of `Q`; so `R` has finite left uniform dimension
   (`LeftFractions.P_85_left`), and left hereditary ∧ left fud ⟹ left Noetherian (Sandomierski,
   `T_274_mirror`).
-/

variable {R : Type u} [Ring R]

/-- **T_101128**: semiprime ∧ left hereditary ∧ right FPF ⟹ left Noetherian. -/
@[dart_ring_theorem]
theorem T_101128 : P_11 R ∧ P_70.left R ∧ P_79.{u}.right R → P_64.left R :=
  fun ⟨h11, h70, h79⟩ => FPFHereditary.P_64_left_of_P_11_of_P_70_left_of_P_79_right h11 h70 h79

/-- Mirror of **T_101128**: semiprime ∧ right hereditary ∧ left FPF ⟹ right Noetherian. -/
theorem T_101128_right : P_11 R ∧ P_70.right R ∧ P_79.{u}.left R → P_64.right R :=
  fun ⟨h11, h70, h79⟩ => FPFHereditary.P_64_left_of_P_11_of_P_70_left_of_P_79_right (R := Rᵐᵒᵖ)
    ((SymmetricRingProperty.symmetric_iff' R P_11).mp h11) h70
    ((RingProperty.left_iff_right_op R).mp h79)

end DartLean
