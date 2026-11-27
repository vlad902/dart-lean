module

public import DartLean.Slop.FPF.FPFKaschHelpers
public import DartLean.Slop.RingTheorems.T_100980

@[expose] public section

universe u

namespace DartLean

/-! # `T_100643` — left FPF ∧ right Kasch ⟹ left self-injective

**Citation.**  None: this project's own proof.  We searched DaRT's publications and the held
papers (Faith–Page's FPF memoir, Page, Faticoni, Camillo).  The closest published result is the
mirror of T. G. Faticoni, *Semi-perfect FPF rings and applications*, J. Algebra 107 (1987)
297–315, Theorem 5.1 (c')⟹(a) (semiperfect ∧ right FPF ∧ left Kasch ⟹ right PF), which assumes
semiperfect and, by the note added in proof, that right regular elements are regular
(`docs/errata.md`); it cannot be cited for this rule.  `T_100643_right` is that
implication's self-injectivity half, without the extra hypothesis; semilocal is implied by
left FPF ∧ right Kasch (`T_100980`).

**Proof** (`FPFKasch.injective_of_P_81_right`; all steps in `DartLean/Slop/FPF/FPFKaschHelpers.lean`).
Write `W = l(J)` (the right socle).
1. Right Kasch gives `r(W) ⊆ J`.  With left FPF, the faithful module `R ⧸ C ⊕ R ⧸ W` is a
   generator whenever `C ∩ W = 0`; its trace lies in `r(C) + J`, so `C = 0` (Lemma 1, left twin).
2. For `e` idempotent mod `J` with `ē R̄` simple, `P_e = {w ∈ W : w e = w}` is a uniform left
   module (`FPFKasch.exists_mul_eq_mul`, from left FPF applied to `R ⧸ L_a ⊕ R ⧸ L_b`).
3. Finitely many such `eᵢ` generate `R` modulo `J`; the cyclic modules `R ⧸ Lᵢ` (`Lᵢ` maximal with
   `Lᵢ ∩ W = {w : w eᵢ = 0}`) are uniform with faithful product, by step 1.  So Faticoni's embedding
   theorem Δ\* (`FPFDeltaStar.exists_ker_le`) applies.
4. For an essential f.g. extension `j : R ↪ M`, the right ideal `I = {g (j 1) : g ∈ Hom(M, R)}`
   satisfies `I + J = R`: otherwise right Kasch gives `y ≠ 0` with `y (I + J) = 0`, `y ∈ P_e`, and
   Δ\* through the uniform injective hull of `R y` gives `γ : M → R` with `γ (j y) ≠ 0`, while
   `γ (j y) = y γ (j 1) = 0`.  So some `g` has `g (j 1)` a unit, and `R` is a retract of `M`.
   Baer's criterion (`FPFDeltaStar.injective_of_forall_retraction`) finishes.

Right FPF is never used.  The opposite-side pairing is essential: R_100365 (local, right FPF, right
Kasch, not right self-injective) refutes "FPF (R) ∧ Kasch (R) ⟹ self-injective (R)".
-/

variable {R : Type u} [Ring R]

/-- **T_100643** (side codes `2:79 ∧ 3:81 ⟹ 2:80`): "ring is finitely pseudo-Frobenius on the left
AND ring is Kasch on the right ===> ring is self-injective on the left". -/
@[dart_ring_theorem]
theorem T_100643 : P_79.{u}.left R ∧ P_81.right R → P_80.left R :=
  fun ⟨hfpf, hK⟩ => FPFKasch.injective_of_P_81_right hfpf (T_100980 ⟨hfpf, hK⟩) hK

/-- **T_100643, mirror** (side codes `3:79 ∧ 2:81 ⟹ 3:80`). -/
theorem T_100643_right : P_79.{u}.right R ∧ P_81.left R → P_80.right R :=
  fun ⟨hfpf, hK⟩ => FPFKasch.injective_of_P_81_right (R := Rᵐᵒᵖ) hfpf
    (P_24.symmetric (T_100980_right ⟨hfpf, hK⟩)) (P_81.well_defined (RingEquiv.opOp R) hK)

end DartLean
