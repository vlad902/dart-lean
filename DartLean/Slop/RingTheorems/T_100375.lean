module

public import DartLean.Slop.FPF.FPFSemiprimeGoldie

@[expose] public section

universe u

namespace DartLean

/-! # `T_100375` — a semiprime, directly irreducible, right FPF ring is prime and Goldie

**Citation** (`T_100375/CITE.yaml`): C. Faith and S. Page, *FPF Ring Theory: Faithful Modules
and Generators of Mod-R*, LMS Lecture Note Series 88, Cambridge University Press (1984),
Theorem 3.4(1) (p. 3.5: a semiprime right FPF ring with no infinite set of orthogonal central
idempotents is a finite product of prime right FPF rings) and Corollary 3.16B (Page, p. 3.21: a
prime right FPF ring is left and right Goldie).

**Proof.** Everything is done left-handed in `FPFSemiprimeGoldie.lean` and applied to `Rᵐᵒᵖ`.
Primeness: for `a R b = 0`, the right annihilator of the ideal `R a R` is `R u` with `u` a central
idempotent (`SPFPF.exists_central_idem`), and `u ∈ {0, 1}`.  Goldie on both sides:
`FPFGoldie.P_86_left_and_right_of_fpf` (the maximal quotient ring is semisimple, Faith–Page 3.16A
gives right denominators).  The product decomposition of 3.4(1) is never formed.

**Statement vs. entry.** Same as the entry; the mirror (left FPF) is `T_100375_mirror`. -/

variable {R : Type u} [Ring R]

@[dart_ring_theorem]
theorem T_100375 :
    P_79.{u}.right R ∧ P_11 R ∧ P_38 R → P_9 R ∧ P_86.left R ∧ P_86.right R :=
  fun ⟨h79, h11, h38⟩ => by
  have h11' : P_11 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_11).1 h11
  have h38' : P_38 Rᵐᵒᵖ := (SymmetricRingProperty.symmetric_iff' R P_38).1 h38
  have hG := FPFGoldie.P_86_left_and_right_of_fpf h11' h79
    (FPFGoldie.noInfCentralOrth_of_P_38 h38')
  exact ⟨(SymmetricRingProperty.symmetric_iff' R P_9).2
      (FPFGoldie.P_9_of_fpf_of_P_38 h11' h79 h38'),
    (RingProperty.left_iff_right_op R).2 hG.2, hG.1⟩

/-- The mirror of `T_100375` (left FPF). -/
theorem T_100375_mirror (h79 : P_79.{u}.left R) (h11 : P_11 R) (h38 : P_38 R) :
    P_9 R ∧ P_86.left R ∧ P_86.right R :=
  ⟨FPFGoldie.P_9_of_fpf_of_P_38 h11 h79 h38,
    FPFGoldie.P_86_left_and_right_of_fpf h11 h79 (FPFGoldie.noInfCentralOrth_of_P_38 h38)⟩

end DartLean
