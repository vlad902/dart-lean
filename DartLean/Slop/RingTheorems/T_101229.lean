module

public import DartLean.Slop.RingTheorems.T_101229.FPFSemihereditaryNoetherian
public import DartLean.Slop.RingTheorems.T_100522

@[expose] public section

universe u

namespace DartLean

/-! # `T_101229` — right Noetherian ∧ left FPF ∧ left semihereditary ⟹ right FPF

Everything is proved for `S = Rᵐᵒᵖ` in `DartLean/Slop/RingTheorems/T_101229/FPFSemihereditaryNoetherian.lean`
(ns `FPFSHNoeth`), where the rule reads: left Noetherian ∧ right FPF ∧ right semihereditary ⟹
left FPF.

1. *Semiprime.* Left semihereditary ⟹ left nonsingular (`isLeftNonsingular_of_semihereditary`),
   and left FPF ∧ left nonsingular ⟹ semiprime (`LOG_000609`, `P_11_of_P_79_left_of_P_73_left`).
2. *Reduction to prime rings* (`P_79_left_of_semiprime`): the Noetherian side gives a finite block
   decomposition by central idempotents; each block is directly irreducible, semiprime and FPF,
   hence prime (Faith–Page 3.4(1)); FPF, Noetherian and semihereditary pass to the blocks, and FPF
   passes back to the finite product (`MP_5_P_79`).
3. *Small's theorem* (L. W. Small, *Semihereditary rings*, Bull. AMS 73 (1967) 656–658; Lam,
   *Lectures on Modules and Rings* (7.64)): right Noetherian ∧ left semihereditary ⟹ right
   semihereditary (`P_71_left_of_P_71_right_of_P_64_left`, read in `Rᵐᵒᵖ`).
4. *Dual trick* (`exists_surjective_of_projective`): over a prime left FPF ring, a nonzero f.g.
   projective right module `P` is a generator — its dual `P*` is a f.g. faithful left module, so a
   generator, and every map `P* → R` is evaluation at an element of `P`. So every nonzero f.g.
   right ideal is a generator.
5. *Conductor lemma* (`exists_mul_mem_of_regular`): for regular `a`, left FPF puts a nonzero ideal
   `B` inside `R a` (Faith–Page 1.13B); `B` is a f.g. right ideal, hence a generator by 4, say
   `∑ φₖ(cₖ) = 1` with `cₖ = rₖ a`; for `b ∈ B` the right Ore condition `b s = a r` makes
   `y = ∑ φₖ(rₖ b)` satisfy `y s = r`, so `b = a y`. Hence `B ⊆ a R`: `R` is right bounded.
6. *Right FPF criterion* (`P_79_left_of_criterion`, the "if" half of Faith–Page 4.7): a f.g.
   faithful right module has a generator killed by no regular element (right bounded + prime), so
   linear algebra over the semisimple classical quotient ring (Goldie; left Goldie by
   Faith–Page 3.16B for the common denominators) gives a nonzero map to `R`, whose image is a
   nonzero f.g. right ideal, a generator by 4.

This uses Small's theorem and the dual trick rather than Alajbegović–Dubrovin's noncommutative
Prüfer theory (H. Alajbegović, N. I. Dubrovin, *Noncommutative Prüfer rings*, J. Algebra 135
(1990) 165–176) and its Morita arguments.
-/

variable {R : Type u} [Ring R]

/-- **T_101229** (`3:64 ∧ 2:79 ∧ 2:71 ⟹ 3:79`): *right Noetherian ∧ left FPF ∧ left
semihereditary ⟹ right FPF.* -/
@[dart_ring_theorem]
theorem T_101229 : P_64.right R ∧ P_79.{u}.left R ∧ P_71.left R → P_79.{u}.right R :=
  fun ⟨h64, h79, h71⟩ =>
    FPFSHNoeth.P_79_left_of_semiprime (S := Rᵐᵒᵖ)
      (P_11.symmetric (P_11_of_P_79_left_of_P_73_left h79
        (isLeftNonsingular_of_semihereditary h71)))
      h64 ((RingProperty.left_iff_right_op R).mp h79) ((RingProperty.left_iff_right_op R).mp h71)

/-- **T_101229, mirror** (`2:64 ∧ 3:79 ∧ 3:71 ⟹ 2:79`). -/
theorem T_101229_left : P_64.left R ∧ P_79.{u}.right R ∧ P_71.right R → P_79.{u}.left R :=
  fun ⟨h64, h79, h71⟩ =>
    FPFSHNoeth.P_79_left_of_semiprime
      ((SymmetricRingProperty.symmetric_iff R P_11).mpr
        (P_11_of_P_79_left_of_P_73_left h79 (isLeftNonsingular_of_semihereditary h71)))
      h64 h79 h71

end DartLean
